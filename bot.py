from __future__ import annotations

import base64
import json
import logging
import os
import re
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

import aiohttp
import discord
from discord import app_commands
from discord.ext import commands, tasks

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s %(levelname)s %(name)s: %(message)s",
)
log = logging.getLogger("automod")

TOKEN = os.getenv("DISCORD_TOKEN")
CONFIG_PATH = Path(os.getenv("CONFIG_PATH", "data/config.json"))

GITHUB_TOKEN = os.getenv("GITHUB_TOKEN", "").strip()
GITHUB_REPO = os.getenv("GITHUB_REPO", "").strip().strip("/")
GITHUB_BRANCH = os.getenv("GITHUB_BRANCH", "main").strip() or "main"
SETTINGS_PATH = os.getenv("SETTINGS_PATH", "settings.json").strip() or "settings.json"
STATE_PATH = os.getenv("STATE_PATH", "state.json").strip() or "state.json"
PANEL_URL = os.getenv("PANEL_URL", "").strip()
REMOTE = bool(GITHUB_TOKEN and "/" in GITHUB_REPO)

CONFIG_SYNC_SECONDS = 20
STATE_PUBLISH_SECONDS = 60

IMAGE_EXTS = {
    ".png", ".jpg", ".jpeg", ".gif", ".webp", ".bmp",
    ".tiff", ".tif", ".heic", ".heif", ".avif",
}
VIDEO_EXTS = {
    ".mp4", ".mov", ".webm", ".mkv", ".avi", ".m4v",
    ".flv", ".wmv", ".mpeg", ".mpg", ".3gp",
}

LINK_RE = re.compile(
    r"https?://[^\s<>]+"
    r"|www\.[^\s<>]+"
    r"|(?:discord\.gg|discord(?:app)?\.com/invite)/[^\s<>]+",
    re.IGNORECASE,
)

DEFAULT_GUILD: dict[str, Any] = {
    "delete_images": True,
    "delete_videos": True,
    "delete_links": True,
    "ignore_admins": True,
    "log_channel_id": None,
    "channels_mode": "all",
    "channels": [],
}

TOGGLES = [
    ("delete_images", "Фото"),
    ("delete_videos", "Видео"),
    ("delete_links", "Ссылки"),
    ("ignore_admins", "Не трогать админов"),
]

BOOL_KEYS = ("delete_images", "delete_videos", "delete_links", "ignore_admins")


def _to_int(value: Any) -> int | None:
    try:
        return int(value)
    except (TypeError, ValueError):
        return None


def normalize_guild(raw: Any) -> dict[str, Any]:
    cfg = dict(DEFAULT_GUILD)
    if isinstance(raw, dict):
        for key in DEFAULT_GUILD:
            if key in raw:
                cfg[key] = raw[key]
    for key in BOOL_KEYS:
        cfg[key] = bool(cfg[key])
    cfg["log_channel_id"] = _to_int(cfg.get("log_channel_id"))
    if cfg.get("channels_mode") not in ("all", "selected"):
        cfg["channels_mode"] = "all"
    channels: list[int] = []
    raw_channels = cfg.get("channels")
    if isinstance(raw_channels, list):
        for item in raw_channels:
            cid = _to_int(item)
            if cid is not None and cid not in channels:
                channels.append(cid)
    cfg["channels"] = channels
    return cfg


def load_local_config() -> dict[str, dict[str, Any]]:
    if not CONFIG_PATH.exists():
        return {}
    try:
        data = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
    except (json.JSONDecodeError, OSError):
        log.warning("Не удалось прочитать %s, начинаю с пустого конфига", CONFIG_PATH)
        return {}
    if not isinstance(data, dict):
        return {}
    return {str(k): normalize_guild(v) for k, v in data.items() if isinstance(v, dict)}


CONFIG: dict[str, dict[str, Any]] = {}
if not REMOTE:
    CONFIG.update(load_local_config())


def save_local_config() -> None:
    if REMOTE:
        return
    CONFIG_PATH.parent.mkdir(parents=True, exist_ok=True)
    tmp = CONFIG_PATH.with_suffix(".tmp")
    tmp.write_text(json.dumps(CONFIG, ensure_ascii=False, indent=2), encoding="utf-8")
    tmp.replace(CONFIG_PATH)


def guild_config(guild_id: int) -> dict[str, Any]:
    gid = str(guild_id)
    cfg = CONFIG.get(gid)
    if cfg is None:
        cfg = normalize_guild(None)
        CONFIG[gid] = cfg
        if not REMOTE:
            save_local_config()
    return cfg


def _replace_config(data: Any) -> None:
    CONFIG.clear()
    if isinstance(data, dict):
        for gid, raw in data.items():
            if isinstance(raw, dict):
                CONFIG[str(gid)] = normalize_guild(raw)


def attachment_kind(attachment: discord.Attachment) -> str | None:
    ctype = (attachment.content_type or "").lower()
    ext = Path(attachment.filename).suffix.lower()
    if ctype.startswith("image/") or ext in IMAGE_EXTS:
        return "image"
    if ctype.startswith("video/") or ext in VIDEO_EXTS:
        return "video"
    return None


def moderation_reasons(message: discord.Message, cfg: dict[str, Any]) -> list[str]:
    reasons: list[str] = []
    kinds = {attachment_kind(a) for a in message.attachments}
    if cfg.get("delete_images") and "image" in kinds:
        reasons.append("фото")
    if cfg.get("delete_videos") and "video" in kinds:
        reasons.append("видео")
    if cfg.get("delete_links") and message.content and LINK_RE.search(message.content):
        reasons.append("ссылка")
    return reasons


def channel_is_monitored(channel: Any, cfg: dict[str, Any]) -> bool:
    if cfg.get("channels_mode") != "selected":
        return True
    ids = set(cfg.get("channels") or [])
    if isinstance(channel, discord.Thread):
        return channel.parent_id in ids
    return getattr(channel, "id", None) in ids


def can_moderate(member: discord.Member, channel: Any) -> bool:
    perms = channel.permissions_for(member)
    return perms.administrator or perms.manage_messages


def is_admin(member: discord.abc.User) -> bool:
    perms = getattr(member, "guild_permissions", None)
    return bool(perms and (perms.administrator or perms.manage_guild))


class GitHubStore:
    API = "https://api.github.com"
    TIMEOUT = aiohttp.ClientTimeout(total=25)

    def __init__(self, session: aiohttp.ClientSession, token: str, repo: str, branch: str) -> None:
        self.session = session
        self.repo = repo
        self.branch = branch
        self.headers = {
            "Authorization": f"Bearer {token}",
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
        }

    def _url(self, path: str) -> str:
        return f"{self.API}/repos/{self.repo}/contents/{path}"

    async def get_file(self, path: str) -> tuple[str | None, str | None]:
        async with self.session.get(
            self._url(path),
            params={"ref": self.branch},
            headers=self.headers,
            timeout=self.TIMEOUT,
        ) as resp:
            if resp.status == 404:
                return None, None
            if resp.status >= 400:
                body = await resp.text()
                raise RuntimeError(f"GET {path}: HTTP {resp.status} {body[:200]}")
            data = await resp.json()
        content = base64.b64decode(data.get("content") or "").decode("utf-8", errors="replace")
        return content, data.get("sha")

    async def put_file(self, path: str, text: str, message: str, sha: str | None = None) -> bool:
        body: dict[str, Any] = {
            "message": message,
            "content": base64.b64encode(text.encode("utf-8")).decode("ascii"),
            "branch": self.branch,
        }
        if sha:
            body["sha"] = sha
        async with self.session.put(
            self._url(path),
            headers=self.headers,
            json=body,
            timeout=self.TIMEOUT,
        ) as resp:
            if resp.status in (200, 201):
                return True
            if resp.status == 409:
                return False
            body_text = await resp.text()
            raise RuntimeError(f"PUT {path}: HTTP {resp.status} {body_text[:200]}")


class AutoModBot(commands.Bot):
    def __init__(self) -> None:
        intents = discord.Intents.default()
        intents.message_content = True
        super().__init__(command_prefix="!", intents=intents)
        self.session: aiohttp.ClientSession | None = None
        self.store: GitHubStore | None = None
        self.last_settings_sha: str | None = None
        self.last_state_core: str | None = None

    async def setup_hook(self) -> None:
        if REMOTE:
            self.session = aiohttp.ClientSession()
            self.store = GitHubStore(self.session, GITHUB_TOKEN, GITHUB_REPO, GITHUB_BRANCH)
            log.info("Настройки читаются из GitHub: %s/%s (ветка %s)", GITHUB_REPO, SETTINGS_PATH, GITHUB_BRANCH)
        else:
            log.info("Режим локальных настроек: %s", CONFIG_PATH)
        await self.tree.sync()
        log.info("Слэш-команды синхронизированы")
        if REMOTE:
            config_sync_loop.start()
            state_publish_loop.start()

    async def on_ready(self) -> None:
        log.info(
            "Бот запущен как %s (id=%s); серверов: %d",
            self.user,
            getattr(self.user, "id", "?"),
            len(self.guilds),
        )
        if REMOTE:
            await publish_state_once()

    async def on_guild_join(self, guild: discord.Guild) -> None:
        log.info("Добавлен на сервер %s (%s)", guild.name, guild.id)
        try:
            self.tree.copy_global_to(guild=guild)
            await self.tree.sync(guild=guild)
        except Exception:
            log.exception("Не удалось синхронизировать команды для сервера %s", guild.id)
        self.last_state_core = None

    async def close(self) -> None:
        if self.session is not None:
            await self.session.close()
            self.session = None
        await super().close()


bot = AutoModBot()


async def sync_config_once() -> None:
    if bot.store is None:
        return
    text, sha = await bot.store.get_file(SETTINGS_PATH)
    if sha is None:
        return
    if sha == bot.last_settings_sha:
        return
    data: Any = {}
    if text:
        try:
            data = json.loads(text)
        except json.JSONDecodeError:
            log.error("%s содержит некорректный JSON — оставляю прежние настройки", SETTINGS_PATH)
            return
    _replace_config(data)
    bot.last_settings_sha = sha
    log.info("Настройки обновлены из репозитория (серверов в конфиге: %d)", len(CONFIG))


@tasks.loop(seconds=CONFIG_SYNC_SECONDS)
async def config_sync_loop() -> None:
    try:
        await sync_config_once()
    except Exception:
        log.exception("Ошибка получения настроек из GitHub")


def build_state_core() -> dict[str, Any]:
    guilds = []
    for guild in sorted(bot.guilds, key=lambda g: g.name.lower()):
        channels = [
            {
                "id": str(ch.id),
                "name": ch.name,
                "category": ch.category.name if ch.category else None,
            }
            for ch in sorted(guild.text_channels, key=lambda c: (c.position, c.name))
        ]
        guilds.append({"id": str(guild.id), "name": guild.name, "channels": channels})
    user = bot.user
    return {
        "bot": {"id": str(user.id) if user else None, "tag": str(user) if user else None},
        "guilds": guilds,
    }


async def publish_state_once() -> None:
    if bot.store is None or not bot.is_ready():
        return
    core = build_state_core()
    core_text = json.dumps(core, ensure_ascii=False, sort_keys=True)
    if core_text == bot.last_state_core:
        return
    payload = {"updated_at": datetime.now(timezone.utc).isoformat(timespec="seconds"), **core}
    text = json.dumps(payload, ensure_ascii=False, indent=2)
    current_text, sha = await bot.store.get_file(STATE_PATH)
    if current_text == text:
        bot.last_state_core = core_text
        return
    ok = await bot.store.put_file(STATE_PATH, text + "\n", "Обновление списка серверов и каналов", sha)
    if ok:
        bot.last_state_core = core_text
        log.info("Список серверов и каналов опубликован в %s", STATE_PATH)


@tasks.loop(seconds=STATE_PUBLISH_SECONDS)
async def state_publish_loop() -> None:
    try:
        await publish_state_once()
    except Exception:
        log.exception("Ошибка публикации состояния в GitHub")


async def log_deletion(message: discord.Message, reasons: list[str], deleted: bool) -> None:
    cfg = guild_config(message.guild.id)
    channel_id = cfg.get("log_channel_id")
    if not channel_id or message.guild is None:
        return
    channel = message.guild.get_channel(int(channel_id))
    if not isinstance(channel, (discord.TextChannel, discord.Thread)):
        return

    embed = discord.Embed(
        title="Сообщение удалено" if deleted else "Нарушение есть, но удалить не удалось",
        color=discord.Color.red() if deleted else discord.Color.orange(),
        timestamp=discord.utils.utcnow(),
    )
    embed.add_field(name="Автор", value=f"{message.author.mention} ({message.author})", inline=True)
    embed.add_field(name="Канал", value=message.channel.mention, inline=True)
    embed.add_field(name="Причина", value=", ".join(reasons), inline=True)
    if message.content:
        embed.add_field(name="Текст", value=message.content[:1024], inline=False)
    if message.attachments:
        names = ", ".join(a.filename for a in message.attachments)[:1024]
        embed.add_field(name="Вложения", value=names, inline=False)
    embed.set_footer(text=f"ID сообщения: {message.id}")

    try:
        await channel.send(embed=embed)
    except discord.Forbidden:
        log.warning("Нет прав писать в канал логов %s (%s)", channel.id, message.guild.id)
    except discord.HTTPException:
        log.exception("Не удалось отправить запись в канал логов")


@bot.event
async def on_message(message: discord.Message) -> None:
    if message.guild is None or message.author.bot:
        return

    cfg = guild_config(message.guild.id)
    if not channel_is_monitored(message.channel, cfg):
        return
    if cfg.get("ignore_admins") and isinstance(message.author, discord.Member):
        if can_moderate(message.author, message.channel):
            return

    reasons = moderation_reasons(message, cfg)
    if not reasons:
        return

    try:
        await message.delete()
        deleted = True
    except discord.NotFound:
        return
    except discord.Forbidden:
        deleted = False
        log.warning(
            "Нет права «Управление сообщениями» в #%s (сервер %s)",
            getattr(message.channel, "name", message.channel.id),
            message.guild.id,
        )
    except discord.HTTPException:
        deleted = False
        log.exception("Ошибка при удалении сообщения")

    await log_deletion(message, reasons, deleted)


def build_settings_embed(guild: discord.Guild, cfg: dict[str, Any]) -> discord.Embed:
    def status(value: Any) -> str:
        return "включено" if value else "выключено"

    log_channel = None
    if cfg.get("log_channel_id"):
        log_channel = guild.get_channel(int(cfg["log_channel_id"]))

    if cfg.get("channels_mode") == "selected":
        names = []
        for cid in cfg.get("channels") or []:
            ch = guild.get_channel(int(cid))
            if ch is not None:
                names.append(ch.mention)
        channels_value = ", ".join(names)[:1024] if names else "не выбрано (бот не следит ни за одним каналом)"
    else:
        channels_value = "все текстовые каналы"

    embed = discord.Embed(
        title="Настройки авто-модерации",
        description="Бот удаляет сообщения с включёнными типами контента и пишет отчёт в канал логов.",
        color=discord.Color.blurple(),
    )
    embed.add_field(name="Фото", value=status(cfg.get("delete_images")), inline=True)
    embed.add_field(name="Видео", value=status(cfg.get("delete_videos")), inline=True)
    embed.add_field(name="Ссылки", value=status(cfg.get("delete_links")), inline=True)
    embed.add_field(name="Не трогать админов и модераторов", value=status(cfg.get("ignore_admins")), inline=True)
    embed.add_field(
        name="Канал для логов",
        value=log_channel.mention if log_channel else "не выбран",
        inline=True,
    )
    embed.add_field(name="Каналы под наблюдением", value=channels_value, inline=False)
    return embed


class SettingsView(discord.ui.View):
    def __init__(self, guild: discord.Guild, author_id: int) -> None:
        super().__init__(timeout=300)
        self.guild = guild
        self.author_id = author_id
        cfg = guild_config(guild.id)

        for key, label in TOGGLES:
            on = bool(cfg.get(key))
            button = discord.ui.Button(
                label=f"{label}: {'вкл' if on else 'выкл'}",
                style=discord.ButtonStyle.success if on else discord.ButtonStyle.secondary,
                custom_id=f"toggle:{key}",
                row=0,
            )
            button.callback = self._make_toggle_callback(key)
            self.add_item(button)

        self.log_select = discord.ui.ChannelSelect(
            placeholder="Выбери канал для логов…",
            channel_types=[discord.ChannelType.text],
            custom_id="log_channel",
            row=1,
            min_values=1,
            max_values=1,
        )
        self.log_select.callback = self._on_log_channel
        self.add_item(self.log_select)

        reset = discord.ui.Button(
            label="Убрать канал логов",
            style=discord.ButtonStyle.danger,
            custom_id="reset_log_channel",
            row=2,
            disabled=not cfg.get("log_channel_id"),
        )
        reset.callback = self._on_reset_log_channel
        self.add_item(reset)

    async def interaction_check(self, interaction: discord.Interaction) -> bool:
        if interaction.user.id != self.author_id:
            await interaction.response.send_message(
                "Это меню открыл другой админ. Открой своё через /settings.",
                ephemeral=True,
            )
            return False
        return True

    def _make_toggle_callback(self, key: str):
        async def callback(interaction: discord.Interaction) -> None:
            cfg = guild_config(self.guild.id)
            cfg[key] = not bool(cfg.get(key))
            save_local_config()
            await self._refresh(interaction)

        return callback

    async def _on_log_channel(self, interaction: discord.Interaction) -> None:
        cfg = guild_config(self.guild.id)
        cfg["log_channel_id"] = self.log_select.values[0].id
        save_local_config()
        await self._refresh(interaction)

    async def _on_reset_log_channel(self, interaction: discord.Interaction) -> None:
        cfg = guild_config(self.guild.id)
        cfg["log_channel_id"] = None
        save_local_config()
        await self._refresh(interaction)

    async def _refresh(self, interaction: discord.Interaction) -> None:
        cfg = guild_config(self.guild.id)
        view = SettingsView(self.guild, self.author_id)
        await interaction.response.edit_message(
            embed=build_settings_embed(self.guild, cfg),
            view=view,
        )


@bot.tree.command(name="settings", description="Настройки авто-модерации (только для админов)")
@app_commands.default_permissions(manage_guild=True)
async def settings(interaction: discord.Interaction) -> None:
    if interaction.guild is None:
        await interaction.response.send_message("Команда работает только на сервере.", ephemeral=True)
        return
    if not is_admin(interaction.user):
        await interaction.response.send_message(
            "Нужны права администратора или «Управление сервером».",
            ephemeral=True,
        )
        return

    cfg = guild_config(interaction.guild.id)
    embed = build_settings_embed(interaction.guild, cfg)

    if REMOTE:
        if PANEL_URL:
            embed.add_field(name="Где менять настройки", value=f"На сайте: {PANEL_URL}", inline=False)
        else:
            embed.add_field(name="Где менять настройки", value="На веб-панели (файл settings.json в репозитории).", inline=False)
        await interaction.response.send_message(embed=embed, ephemeral=True)
        return

    view = SettingsView(interaction.guild, interaction.user.id)
    await interaction.response.send_message(embed=embed, view=view, ephemeral=True)


@bot.tree.error
async def on_app_command_error(interaction: discord.Interaction, error: app_commands.AppCommandError) -> None:
    log.error("Ошибка в слэш-команде: %s", error)


def main() -> None:
    if not TOKEN:
        raise SystemExit("Не задана переменная окружения DISCORD_TOKEN")
    bot.run(TOKEN)


if __name__ == "__main__":
    main()

from __future__ import annotations

import json
import logging
import os
import re
from pathlib import Path
from typing import Any

import discord
from discord import app_commands
from discord.ext import commands

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s %(levelname)s %(name)s: %(message)s",
)
log = logging.getLogger("automod")

TOKEN = os.getenv("DISCORD_TOKEN")
CONFIG_PATH = Path(os.getenv("CONFIG_PATH", "data/config.json"))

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
}

TOGGLES = [
    ("delete_images", "Фото"),
    ("delete_videos", "Видео"),
    ("delete_links", "Ссылки"),
    ("ignore_admins", "Не трогать админов"),
]


def load_config() -> dict[str, Any]:
    if CONFIG_PATH.exists():
        try:
            data = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
            if isinstance(data, dict):
                return data
        except (json.JSONDecodeError, OSError):
            log.warning("Не удалось прочитать %s, начинаю с пустого конфига", CONFIG_PATH)
    return {}


def save_config(data: dict[str, Any]) -> None:
    CONFIG_PATH.parent.mkdir(parents=True, exist_ok=True)
    tmp = CONFIG_PATH.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding="utf-8")
    tmp.replace(CONFIG_PATH)


CONFIG = load_config()


def guild_config(guild_id: int) -> dict[str, Any]:
    gid = str(guild_id)
    cfg = CONFIG.get(gid)
    if not isinstance(cfg, dict):
        cfg = dict(DEFAULT_GUILD)
        CONFIG[gid] = cfg
        save_config(CONFIG)
    else:
        changed = False
        for key, value in DEFAULT_GUILD.items():
            if key not in cfg:
                cfg[key] = value
                changed = True
        if changed:
            save_config(CONFIG)
    return cfg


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


def can_moderate(member: discord.Member, channel: discord.abc.GuildChannel) -> bool:
    perms = channel.permissions_for(member)
    return perms.administrator or perms.manage_messages


def is_admin(member: discord.abc.User) -> bool:
    perms = getattr(member, "guild_permissions", None)
    return bool(perms and (perms.administrator or perms.manage_guild))


class AutoModBot(commands.Bot):
    def __init__(self) -> None:
        intents = discord.Intents.default()
        intents.message_content = True
        super().__init__(command_prefix="!", intents=intents)

    async def setup_hook(self) -> None:
        await self.tree.sync()
        log.info("Слэш-команды синхронизированы")

    async def on_ready(self) -> None:
        log.info("Бот запущен как %s (id=%s)", self.user, getattr(self.user, "id", "?"))


bot = AutoModBot()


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
            save_config(CONFIG)
            await self._refresh(interaction)

        return callback

    async def _on_log_channel(self, interaction: discord.Interaction) -> None:
        cfg = guild_config(self.guild.id)
        cfg["log_channel_id"] = self.log_select.values[0].id
        save_config(CONFIG)
        await self._refresh(interaction)

    async def _on_reset_log_channel(self, interaction: discord.Interaction) -> None:
        cfg = guild_config(self.guild.id)
        cfg["log_channel_id"] = None
        save_config(CONFIG)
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
    view = SettingsView(interaction.guild, interaction.user.id)
    await interaction.response.send_message(
        embed=build_settings_embed(interaction.guild, cfg),
        view=view,
        ephemeral=True,
    )


@bot.tree.error
async def on_app_command_error(interaction: discord.Interaction, error: app_commands.AppCommandError) -> None:
    log.error("Ошибка в слэш-команде: %s", error)


def main() -> None:
    if not TOKEN:
        raise SystemExit("Не задана переменная окружения DISCORD_TOKEN")
    bot.run(TOKEN)


if __name__ == "__main__":
    main()

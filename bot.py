from __future__ import annotations

import asyncio
import base64
import difflib
import json
import logging
import math
import os
import random
import re
import time
from collections import deque
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, NamedTuple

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
BALANCES_PATH = os.getenv("BALANCES_PATH", "balances.json").strip() or "balances.json"
BALANCES_LOCAL_PATH = Path(os.getenv("BALANCES_LOCAL_PATH", "data/balances.json"))
PROGRESS_PATH = os.getenv("PROGRESS_PATH", "progress.json").strip() or "progress.json"
PROGRESS_LOCAL_PATH = Path(os.getenv("PROGRESS_LOCAL_PATH", "data/progress.json"))
COOLDOWNS_PATH = os.getenv("COOLDOWNS_PATH", "cooldowns.json").strip() or "cooldowns.json"
COOLDOWNS_LOCAL_PATH = Path(os.getenv("COOLDOWNS_LOCAL_PATH", "data/cooldowns.json"))
REMOTE = bool(GITHUB_TOKEN and "/" in GITHUB_REPO)

CONFIG_SYNC_SECONDS = 5
STATE_PUBLISH_SECONDS = 60
BALANCES_SAVE_SECONDS = 5
NOTICE_LIFETIME = 10.0
NOTICE_THREAD_NAME = "Уведомление"
NOTICE_THREADS: dict[tuple[int, int], int] = {}
NOTICE_LOCKS: dict[tuple[int, int], asyncio.Lock] = {}
NOTICE_DELETE_TASKS: dict[tuple[int, int], asyncio.Task[None]] = {}
NOTICE_THREAD_GENERATIONS: dict[tuple[int, int], int] = {}

IMAGE_EXTS = {
    ".png", ".jpg", ".jpeg", ".webp", ".bmp",
    ".tiff", ".tif", ".heic", ".heif", ".avif",
}
GIF_EXTS = {".gif"}
VIDEO_EXTS = {
    ".mp4", ".mov", ".webm", ".mkv", ".avi", ".m4v",
    ".flv", ".wmv", ".mpeg", ".mpg", ".3gp",
}
AUDIO_EXTS = {
    ".mp3", ".wav", ".ogg", ".oga", ".opus", ".flac",
    ".m4a", ".aac", ".wma", ".aiff", ".aif", ".mid", ".midi", ".amr",
}

LINK_RE = re.compile(
    r"https?://[^\s<>]+"
    r"|www\.[^\s<>]+"
    r"|(?:discord\.gg|discord(?:app)?\.com/invite)/[^\s<>]+",
    re.IGNORECASE,
)

RULE_KEYS = (
    "delete_images", "delete_videos", "delete_gifs", "delete_music",
    "delete_files", "delete_stickers", "delete_links", "delete_text",
)

DEFAULT_RULES: dict[str, bool] = {
    "delete_images": True,
    "delete_videos": True,
    "delete_gifs": True,
    "delete_music": False,
    "delete_files": False,
    "delete_stickers": False,
    "delete_links": True,
    "delete_text": False,
}

DEFAULT_GUILD: dict[str, Any] = {
    "default": dict(DEFAULT_RULES),
    "channels": {},
    "log_channel_id": None,
    "cooldowns": {},
    "blocked_commands": {},
}

COOLDOWN_DEFAULT = 0.0
COOLDOWN_MAX = 86400.0
COOLDOWN_SCOPE = "user"


def _to_seconds(value: Any) -> float:
    try:
        number = float(value)
    except (TypeError, ValueError):
        return COOLDOWN_DEFAULT
    if not math.isfinite(number):
        return COOLDOWN_DEFAULT
    if number <= 0:
        return COOLDOWN_DEFAULT
    if number > COOLDOWN_MAX:
        return COOLDOWN_MAX
    return round(number, 1)


def normalize_cooldowns(raw: Any) -> dict[str, float]:
    out: dict[str, float] = {}
    if not isinstance(raw, dict):
        return out
    for name, value in raw.items():
        seconds = _to_seconds(value)
        if seconds > 0:
            out[str(name).strip().casefold()] = seconds
    return out


def normalize_blocked_commands(raw: Any) -> dict[str, list[str]]:
    """Заблокированные команды по каналам: {channel_id: ["команда", ...]}."""
    out: dict[str, list[str]] = {}
    if not isinstance(raw, dict):
        return out
    for cid_raw, names in raw.items():
        cid = _to_int(cid_raw)
        if cid is None or not isinstance(names, list):
            continue
        clean = sorted({str(n).strip().casefold() for n in names if str(n).strip()})
        if clean:
            out[str(cid)] = clean
    return out


def cooldown_get(cfg: dict[str, Any], command_name: str) -> float:
    cooldowns = cfg.get("cooldowns") if isinstance(cfg, dict) else None
    if not isinstance(cooldowns, dict):
        return COOLDOWN_DEFAULT
    return _to_seconds(cooldowns.get(command_name.casefold(), 0))


def cooldown_set(cfg: dict[str, Any], command_name: str, seconds: Any) -> None:
    cooldowns = cfg.get("cooldowns")
    if not isinstance(cooldowns, dict):
        cooldowns = {}
        cfg["cooldowns"] = cooldowns
    key = command_name.casefold()
    value = _to_seconds(seconds)
    if value > 0:
        cooldowns[key] = value
    else:
        cooldowns.pop(key, None)

HI_VARIANTS: tuple[str, ...] = (
    "Привет петушара 🐓",
    "Дарова",
    "Ну привет 🥵",
    "Пока.",
)
FORBIDDEN_REPLY = "Ты далбоёб? Ты не видишь как канал называется?"


# Картинки к командам лежат в репозитории (images/) и раздаются через GitHub Pages.
# Бот хранит только URL — сами файлы не качаются: 0 байт оперативки и диска бота.
IMAGES_BASE_URL = os.getenv("IMAGES_BASE_URL", "https://ccproxy111-ai.github.io/zv-ds-bot/images").rstrip("/")


def _image_url(name: str) -> str:
    return f"{IMAGES_BASE_URL}/{name}.png"


def image_embed(name: str, color: discord.Color | None = None) -> discord.Embed:
    embed = discord.Embed(color=color or discord.Color.blurple())
    embed.set_thumbnail(url=_image_url(name))
    return embed


def attach_image(embed: discord.Embed, name: str) -> discord.Embed:
    embed.set_thumbnail(url=_image_url(name))
    return embed


def pick_hi_reply() -> str:
    return random.choice(HI_VARIANTS)


def _to_int(value: Any) -> int | None:
    try:
        return int(value)
    except (TypeError, ValueError):
        return None


def normalize_rules(raw: Any, fallback: dict[str, bool] | None = None) -> dict[str, bool]:
    base = fallback if isinstance(fallback, dict) else DEFAULT_RULES
    out: dict[str, bool] = {}
    for key in RULE_KEYS:
        if isinstance(raw, dict) and key in raw:
            out[key] = bool(raw[key])
        else:
            out[key] = bool(base.get(key, DEFAULT_RULES[key]))
    return out


def normalize_guild(raw: Any) -> dict[str, Any]:
    src = raw if isinstance(raw, dict) else {}
    raw_channels = src.get("channels")
    has_new = ("default" in src) or isinstance(raw_channels, dict)
    overrides: dict[str, dict[str, bool]] = {}
    if has_new:
        default_rules = normalize_rules(src.get("default"), DEFAULT_RULES)
        if isinstance(raw_channels, dict):
            for cid_raw, rules_raw in raw_channels.items():
                cid = _to_int(cid_raw)
                if cid is not None and isinstance(rules_raw, dict):
                    overrides[str(cid)] = normalize_rules(rules_raw, default_rules)
    else:
        old_rules = normalize_rules(src, DEFAULT_RULES)
        if src.get("channels_mode") == "selected":
            default_rules = {key: False for key in RULE_KEYS}
            if isinstance(raw_channels, list):
                for item in raw_channels:
                    cid = _to_int(item)
                    if cid is not None:
                        overrides[str(cid)] = dict(old_rules)
        else:
            default_rules = old_rules
    return {
        "default": default_rules,
        "channels": overrides,
        "log_channel_id": _to_int(src.get("log_channel_id")),
        "cooldowns": normalize_cooldowns(src.get("cooldowns")),
        "blocked_commands": normalize_blocked_commands(src.get("blocked_commands")),
    }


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


BALANCES: dict[str, dict[str, int]] = {}
BALANCES_SHA: str | None = None
BALANCES_ETAG: str | None = None
BALANCES_DIRTY = False
BALANCES_VERSION = 0
BALANCES_LOADED = not REMOTE


def monkey_word(amount: int) -> str:
    n = abs(int(amount)) % 100
    if 11 <= n <= 14:
        return "обезьянок"
    last = n % 10
    if last == 1:
        return "обезьянка"
    if 2 <= last <= 4:
        return "обезьянки"
    return "обезьянок"


def format_monkeys(amount: int) -> str:
    return f"{amount} {monkey_word(amount)}"


def normalize_balances(raw: Any) -> dict[str, dict[str, int]]:
    out: dict[str, dict[str, int]] = {}
    if not isinstance(raw, dict):
        return out
    for gid, users in raw.items():
        if not isinstance(users, dict):
            continue
        clean: dict[str, int] = {}
        for uid, value in users.items():
            number = _to_int(value)
            if number is not None and number != 0:
                clean[str(uid)] = number
        if clean:
            out[str(gid)] = clean
    return out


def load_local_balances() -> None:
    BALANCES.clear()
    try:
        if not BALANCES_LOCAL_PATH.exists():
            return
        data = json.loads(BALANCES_LOCAL_PATH.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        log.warning("Не удалось прочитать %s, балансы начинаю с пустых", BALANCES_LOCAL_PATH)
        return
    BALANCES.update(normalize_balances(data))


def save_local_balances() -> bool:
    if REMOTE:
        return False
    try:
        BALANCES_LOCAL_PATH.parent.mkdir(parents=True, exist_ok=True)
        tmp = BALANCES_LOCAL_PATH.with_suffix(".tmp")
        tmp.write_text(json.dumps(BALANCES, ensure_ascii=False, indent=2), encoding="utf-8")
        tmp.replace(BALANCES_LOCAL_PATH)
        return True
    except OSError:
        log.exception("Не удалось сохранить локальные балансы в %s", BALANCES_LOCAL_PATH)
        return False


if not REMOTE:
    load_local_balances()


def balance_get(guild_id: int, user_id: int) -> int:
    return BALANCES.get(str(guild_id), {}).get(str(user_id), 0)


def balance_add(guild_id: int, user_id: int, amount: int, allow_negative: bool = False) -> int:
    global BALANCES_DIRTY, BALANCES_VERSION
    gid, uid = str(guild_id), str(user_id)
    users = BALANCES.setdefault(gid, {})
    current = users.get(uid, 0)
    new_value = current + int(amount)
    if new_value < 0 and not allow_negative and current >= 0:
        new_value = 0
    if new_value != 0:
        users[uid] = new_value
    else:
        users.pop(uid, None)
    BALANCES_DIRTY = True
    BALANCES_VERSION += 1
    if not REMOTE:
        save_local_balances()
        BALANCES_DIRTY = False
    return new_value


def balance_top(guild_id: int, limit: int = 5) -> list[tuple[int, int]]:
    totals: dict[int, int] = {}
    for uid_raw, amount in BALANCES.get(str(guild_id), {}).items():
        uid = _to_int(uid_raw)
        if uid is not None and amount > 0:
            totals[uid] = totals.get(uid, 0) + amount
    for uid_raw, entry in PROGRESS.get(str(guild_id), {}).items():
        if not isinstance(entry, dict):
            continue
        uid = _to_int(uid_raw)
        bank = _to_int(entry.get("bank")) or 0
        if uid is not None and bank > 0:
            totals[uid] = totals.get(uid, 0) + bank
    rows = sorted(totals.items(), key=lambda item: (-item[1], item[0]))
    return rows[:limit]


async def load_balances_remote() -> None:
    global BALANCES_SHA, BALANCES_LOADED, BALANCES_ETAG
    if bot.store is None:
        return
    try:
        text, sha, etag, _not_modified = await bot.store.get_file(BALANCES_PATH)
    except Exception:
        log.exception("Не удалось прочитать %s из GitHub", BALANCES_PATH)
        return
    BALANCES_SHA = sha
    BALANCES_ETAG = etag
    if text:
        try:
            data = json.loads(text)
        except json.JSONDecodeError:
            log.error("%s содержит некорректный JSON — оставляю текущие балансы", BALANCES_PATH)
            return
        BALANCES.clear()
        BALANCES.update(normalize_balances(data))
    BALANCES_LOADED = True
    log.info("Балансы загружены (серверов: %d)", len(BALANCES))


async def save_balances_remote(force: bool = False) -> bool:
    global BALANCES_SHA, BALANCES_DIRTY, BALANCES_ETAG
    if bot.store is None or not BALANCES_LOADED:
        return False
    if not BALANCES_DIRTY and not force:
        return True
    version = BALANCES_VERSION
    text = json.dumps(BALANCES, ensure_ascii=False, sort_keys=True, indent=2) + "\n"
    for _attempt in range(2):
        try:
            ok = await bot.store.put_file(BALANCES_PATH, text, "Обновление балансов обезьянок", BALANCES_SHA)
        except Exception:
            log.exception("Не удалось сохранить балансы в GitHub")
            return False
        if ok:
            if BALANCES_VERSION == version:
                BALANCES_DIRTY = False
            try:
                _text, sha, etag, _not_modified = await bot.store.get_file(BALANCES_PATH)
                BALANCES_SHA = sha
                BALANCES_ETAG = etag
            except Exception:
                pass
            return True
        try:
            _text, sha, etag, _not_modified = await bot.store.get_file(BALANCES_PATH)
            BALANCES_SHA = sha
            BALANCES_ETAG = etag
        except Exception:
            return False
    return False


async def refresh_balances_remote() -> None:
    """Подхватывает изменения balances.json, сделанные с сайта (например, правка балансов)."""
    global BALANCES_SHA, BALANCES_ETAG
    if bot.store is None or not BALANCES_LOADED or BALANCES_DIRTY:
        return
    try:
        text, sha, etag, not_modified = await bot.store.get_file(BALANCES_PATH, BALANCES_ETAG)
    except Exception:
        log.exception("Не удалось обновить балансы из GitHub")
        return
    if etag:
        BALANCES_ETAG = etag
    if not_modified or sha is None or sha == BALANCES_SHA:
        return
    if not text:
        BALANCES_SHA = sha
        return
    try:
        data = json.loads(text)
    except json.JSONDecodeError:
        log.error("%s содержит некорректный JSON — оставляю текущие балансы", BALANCES_PATH)
        return
    fresh = normalize_balances(data)
    if fresh != BALANCES:
        BALANCES.clear()
        BALANCES.update(fresh)
        log.info("Балансы обновлены из GitHub (изменения с сайта)")
    BALANCES_SHA = sha


@tasks.loop(seconds=BALANCES_SAVE_SECONDS)
async def balances_save_loop() -> None:
    global BALANCES_DIRTY
    try:
        if not BALANCES_LOADED:
            if REMOTE:
                await load_balances_remote()
            return
        if BALANCES_DIRTY:
            if REMOTE:
                await save_balances_remote()
            else:
                if save_local_balances():
                    BALANCES_DIRTY = False
        elif REMOTE:
            await refresh_balances_remote()
    except Exception:
        log.exception("Ошибка сохранения балансов")


PROGRESS: dict[str, dict[str, dict[str, int]]] = {}
PROGRESS_SHA: str | None = None
PROGRESS_DIRTY = False
PROGRESS_VERSION = 0
PROGRESS_LOADED = not REMOTE


def normalize_progress(raw: Any) -> dict[str, dict[str, dict[str, int]]]:
    out: dict[str, dict[str, dict[str, int]]] = {}
    if not isinstance(raw, dict):
        return out
    for gid, users in raw.items():
        if not isinstance(users, dict):
            continue
        clean: dict[str, dict[str, int]] = {}
        for uid, entry in users.items():
            if not isinstance(entry, dict):
                continue
            quota = max(0, _to_int(entry.get("work_quota")) or 0)
            poop = max(0, _to_int(entry.get("poop")) or 0)
            bank = max(0, _to_int(entry.get("bank")) or 0)
            jerk = max(0, _to_int(entry.get("jerk")) or 0)
            pee = max(0, _to_int(entry.get("pee")) or 0)
            burp = max(0, _to_int(entry.get("burp")) or 0)
            fart = max(0, _to_int(entry.get("fart")) or 0)
            if quota > 0 or poop > 0 or bank > 0 or jerk > 0 or pee > 0 or burp > 0 or fart > 0:
                clean[str(uid)] = {
                    "work_quota": quota, "poop": poop, "bank": bank, "jerk": jerk, "pee": pee,
                    "burp": burp, "fart": fart,
                }
        if clean:
            out[str(gid)] = clean
    return out


def load_local_progress() -> None:
    PROGRESS.clear()
    try:
        if not PROGRESS_LOCAL_PATH.exists():
            return
        data = json.loads(PROGRESS_LOCAL_PATH.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        log.warning("Не удалось прочитать %s, прогресс начинаю с пустого", PROGRESS_LOCAL_PATH)
        return
    PROGRESS.update(normalize_progress(data))


def save_local_progress() -> bool:
    if REMOTE:
        return False
    try:
        PROGRESS_LOCAL_PATH.parent.mkdir(parents=True, exist_ok=True)
        tmp = PROGRESS_LOCAL_PATH.with_suffix(".tmp")
        tmp.write_text(json.dumps(PROGRESS, ensure_ascii=False, indent=2), encoding="utf-8")
        tmp.replace(PROGRESS_LOCAL_PATH)
        return True
    except OSError:
        log.exception("Не удалось сохранить локальный прогресс в %s", PROGRESS_LOCAL_PATH)
        return False


if not REMOTE:
    load_local_progress()


def progress_get(guild_id: int, user_id: int) -> dict[str, int]:
    entry = PROGRESS.get(str(guild_id), {}).get(str(user_id))
    if isinstance(entry, dict):
        return entry
    return {"work_quota": 0, "poop": 0, "bank": 0, "jerk": 0, "pee": 0, "burp": 0, "fart": 0}


def progress_set(guild_id: int, user_id: int, key: str, value: int) -> None:
    global PROGRESS_DIRTY, PROGRESS_VERSION
    gid, uid = str(guild_id), str(user_id)
    users = PROGRESS.setdefault(gid, {})
    entry = users.setdefault(uid, {"work_quota": 0, "poop": 0, "bank": 0, "jerk": 0, "pee": 0, "burp": 0, "fart": 0})
    entry[key] = max(0, int(value))
    if all(int(entry.get(k, 0)) == 0 for k in ("work_quota", "poop", "bank", "jerk", "pee", "burp", "fart")):
        users.pop(uid, None)
        if not users:
            PROGRESS.pop(gid, None)
    PROGRESS_DIRTY = True
    PROGRESS_VERSION += 1
    if not REMOTE:
        save_local_progress()
        PROGRESS_DIRTY = False


def progress_add(guild_id: int, user_id: int, key: str, amount: int) -> int:
    current = progress_get(guild_id, user_id).get(key, 0)
    new_value = max(0, int(current) + int(amount))
    progress_set(guild_id, user_id, key, new_value)
    return new_value


def poop_top(guild_id: int, limit: int = 5) -> list[tuple[int, int]]:
    users = PROGRESS.get(str(guild_id), {})
    rows: list[tuple[int, int]] = []
    for uid_raw, entry in users.items():
        if not isinstance(entry, dict):
            continue
        uid = _to_int(uid_raw)
        grams = _to_int(entry.get("poop")) or 0
        if uid is not None and grams > 0:
            rows.append((uid, grams))
    rows.sort(key=lambda item: (-item[1], item[0]))
    return rows[:limit]


async def load_progress_remote() -> None:
    global PROGRESS_SHA, PROGRESS_LOADED
    if bot.store is None:
        return
    try:
        text, sha, _etag, _not_modified = await bot.store.get_file(PROGRESS_PATH)
    except Exception:
        log.exception("Не удалось прочитать %s из GitHub", PROGRESS_PATH)
        return
    PROGRESS_SHA = sha
    if text:
        try:
            data = json.loads(text)
        except json.JSONDecodeError:
            log.error("%s содержит некорректный JSON — оставляю текущий прогресс", PROGRESS_PATH)
            return
        PROGRESS.clear()
        PROGRESS.update(normalize_progress(data))
    PROGRESS_LOADED = True
    log.info("Прогресс загружен (серверов: %d)", len(PROGRESS))


async def save_progress_remote(force: bool = False) -> bool:
    global PROGRESS_SHA, PROGRESS_DIRTY
    if bot.store is None or not PROGRESS_LOADED:
        return False
    if not PROGRESS_DIRTY and not force:
        return True
    version = PROGRESS_VERSION
    text = json.dumps(PROGRESS, ensure_ascii=False, sort_keys=True, indent=2) + "\n"
    for _attempt in range(2):
        try:
            ok = await bot.store.put_file(PROGRESS_PATH, text, "Обновление прогресса (работа и какашки)", PROGRESS_SHA)
        except Exception:
            log.exception("Не удалось сохранить прогресс в GitHub")
            return False
        if ok:
            if PROGRESS_VERSION == version:
                PROGRESS_DIRTY = False
            try:
                _text, sha, _etag, _not_modified = await bot.store.get_file(PROGRESS_PATH)
                PROGRESS_SHA = sha
            except Exception:
                pass
            return True
        try:
            _text, sha, _etag, _not_modified = await bot.store.get_file(PROGRESS_PATH)
            PROGRESS_SHA = sha
        except Exception:
            return False
    return False


@tasks.loop(seconds=BALANCES_SAVE_SECONDS)
async def progress_save_loop() -> None:
    global PROGRESS_DIRTY
    try:
        if not PROGRESS_LOADED:
            if REMOTE:
                await load_progress_remote()
            return
        if PROGRESS_DIRTY:
            if REMOTE:
                await save_progress_remote()
            else:
                if save_local_progress():
                    PROGRESS_DIRTY = False
    except Exception:
        log.exception("Ошибка сохранения прогресса")


def _replace_config(data: Any) -> None:
    CONFIG.clear()
    if isinstance(data, dict):
        for gid, raw in data.items():
            if isinstance(raw, dict):
                CONFIG[str(gid)] = normalize_guild(raw)


def attachment_kind(attachment: discord.Attachment) -> str:
    ctype = (attachment.content_type or "").lower()
    ext = Path(attachment.filename).suffix.lower()
    if ctype == "image/gif" or ext in GIF_EXTS:
        return "gif"
    if ctype.startswith("image/") or ext in IMAGE_EXTS:
        return "image"
    if ctype.startswith("video/") or ext in VIDEO_EXTS:
        return "video"
    if ctype.startswith("audio/") or ext in AUDIO_EXTS:
        return "audio"
    return "file"


def moderation_reasons(message: discord.Message, rules: dict[str, Any]) -> list[str]:
    reasons: list[str] = []
    if message.attachments and (
        rules.get("delete_images")
        or rules.get("delete_videos")
        or rules.get("delete_gifs")
        or rules.get("delete_music")
        or rules.get("delete_files")
    ):
        kinds = {attachment_kind(a) for a in message.attachments}
        if rules.get("delete_images") and "image" in kinds:
            reasons.append("фото")
        if rules.get("delete_videos") and "video" in kinds:
            reasons.append("видео")
        if rules.get("delete_gifs") and "gif" in kinds:
            reasons.append("гифка")
        if rules.get("delete_music") and "audio" in kinds:
            reasons.append("музыка")
        if rules.get("delete_files") and "file" in kinds:
            reasons.append("файл")
    if rules.get("delete_stickers") and getattr(message, "stickers", None):
        reasons.append("стикер")
    content = message.content or ""
    if rules.get("delete_links") and content and LINK_RE.search(content):
        reasons.append("ссылка")
    if rules.get("delete_text") and content and content.strip():
        reasons.append("текст")
    return reasons


def rules_for_channel(cfg: dict[str, Any], channel: Any) -> dict[str, bool]:
    cid = channel.parent_id if isinstance(channel, discord.Thread) else getattr(channel, "id", None)
    overrides = cfg.get("channels") or {}
    if cid is not None:
        own = overrides.get(str(cid))
        if isinstance(own, dict):
            return own
    default = cfg.get("default")
    return default if isinstance(default, dict) else DEFAULT_RULES


def blocked_commands_for_channel(cfg: dict[str, Any], channel: Any) -> set[str]:
    """Множество заблокированных команд (в нижнем регистре) для канала/ветки."""
    cid = channel.parent_id if isinstance(channel, discord.Thread) else getattr(channel, "id", None)
    blocks = cfg.get("blocked_commands") or {}
    names = blocks.get(str(cid)) if cid is not None else None
    return set(names) if isinstance(names, list) else set()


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

    async def get_file(
        self, path: str, etag: str | None = None
    ) -> tuple[str | None, str | None, str | None, bool]:
        headers = self.headers if not etag else {**self.headers, "If-None-Match": etag}
        async with self.session.get(
            self._url(path),
            params={"ref": self.branch},
            headers=headers,
            timeout=self.TIMEOUT,
        ) as resp:
            if resp.status == 304:
                return None, None, etag, True
            if resp.status == 404:
                return None, None, None, False
            if resp.status >= 400:
                body = await resp.text()
                raise RuntimeError(f"GET {path}: HTTP {resp.status} {body[:200]}")
            data = await resp.json()
            new_etag = resp.headers.get("ETag")
        content = base64.b64decode(data.get("content") or "").decode("utf-8", errors="replace")
        return content, data.get("sha"), new_etag, False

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
        intents.members = True
        super().__init__(command_prefix="!", intents=intents, help_command=None, max_messages=None)
        self.session: aiohttp.ClientSession | None = None
        self.store: GitHubStore | None = None
        self.last_settings_sha: str | None = None
        self.settings_etag: str | None = None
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
        balances_save_loop.start()
        progress_save_loop.start()
        cooldowns_save_loop.start()
        maintenance_loop.start()

    async def on_ready(self) -> None:
        log.info(
            "Бот запущен как %s (id=%s); серверов: %d",
            self.user,
            getattr(self.user, "id", "?"),
            len(self.guilds),
        )
        if REMOTE:
            await publish_state_once()
            if not BALANCES_LOADED:
                await load_balances_remote()
            if not PROGRESS_LOADED:
                await load_progress_remote()
            if not COOLDOWNS_LOADED:
                await load_command_cooldowns_remote()
        if not getattr(self, "_commands_synced", False):
            self._commands_synced = True
            for guild in self.guilds:
                try:
                    self.tree.copy_global_to(guild=guild)
                    await self.tree.sync(guild=guild)
                    log.info("Слэш-команды синхронизированы для сервера %s", guild.id)
                except Exception:
                    log.exception("Не удалось синхронизировать команды для сервера %s", guild.id)
        if not getattr(self, "_notice_cleanup_done", False):
            self._notice_cleanup_done = True
            asyncio.create_task(cleanup_legacy_notice_threads())

    async def on_guild_join(self, guild: discord.Guild) -> None:
        log.info("Добавлен на сервер %s (%s)", guild.name, guild.id)
        try:
            self.tree.copy_global_to(guild=guild)
            await self.tree.sync(guild=guild)
        except Exception:
            log.exception("Не удалось синхронизировать команды для сервера %s", guild.id)
        self.last_state_core = None

    async def close(self) -> None:
        try:
            if REMOTE and BALANCES_LOADED and BALANCES_DIRTY:
                await save_balances_remote()
            elif not REMOTE and BALANCES_DIRTY:
                save_local_balances()
        except Exception:
            log.exception("Не удалось сохранить балансы при остановке")
        try:
            if REMOTE and PROGRESS_LOADED and PROGRESS_DIRTY:
                await save_progress_remote()
            elif not REMOTE and PROGRESS_DIRTY:
                save_local_progress()
        except Exception:
            log.exception("Не удалось сохранить прогресс при остановке")
        try:
            if REMOTE and COOLDOWNS_LOADED and COOLDOWNS_DIRTY:
                await save_command_cooldowns_remote()
            elif not REMOTE and COOLDOWNS_DIRTY:
                save_local_command_cooldowns()
        except Exception:
            log.exception("Не удалось сохранить кулдауны при остановке")
        if self.session is not None:
            await self.session.close()
            self.session = None
        await super().close()


bot = AutoModBot()


async def sync_config_once() -> None:
    if bot.store is None:
        return
    text, sha, etag, not_modified = await bot.store.get_file(SETTINGS_PATH, bot.settings_etag)
    if etag:
        bot.settings_etag = etag
    if not_modified or sha is None:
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
    try:
        await publish_state_once()
    except Exception:
        log.exception("Не удалось опубликовать подтверждение применения настроек")


@tasks.loop(seconds=CONFIG_SYNC_SECONDS)
async def config_sync_loop() -> None:
    try:
        await sync_config_once()
    except Exception:
        log.exception("Ошибка получения настроек из GitHub")


def build_command_catalog() -> list[dict[str, Any]]:
    global _COMMAND_CATALOG_CACHE
    if _COMMAND_CATALOG_CACHE is not None:
        return _COMMAND_CATALOG_CACHE
    catalog: dict[str, dict[str, Any]] = {}
    for command in bot.commands:
        catalog[command.name] = {
            "name": command.name,
            "description": command.short_doc or "",
            "prefix": True,
            "slash": False,
        }
    for command in bot.tree.get_commands():
        item = catalog.setdefault(
            command.name,
            {"name": command.name, "description": "", "prefix": False, "slash": False},
        )
        item["slash"] = True
        if command.description:
            item["description"] = command.description
    _COMMAND_CATALOG_CACHE = [catalog[name] for name in sorted(catalog)]
    return _COMMAND_CATALOG_CACHE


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
        members = [
            {"id": str(m.id), "name": m.display_name or m.name}
            for m in sorted(
                (x for x in guild.members if not x.bot),
                key=lambda x: (x.display_name or x.name).lower(),
            )
        ]
        guilds.append({"id": str(guild.id), "name": guild.name, "channels": channels, "members": members})
    user = bot.user
    return {
        "bot": {"id": str(user.id) if user else None, "tag": str(user) if user else None},
        "guilds": guilds,
        "commands": build_command_catalog(),
        "settings_sha": bot.last_settings_sha,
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
    current_text, sha, _etag, _not_modified = await bot.store.get_file(STATE_PATH)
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


@tasks.loop(seconds=60)
async def maintenance_loop() -> None:
    try:
        prune_expired_cooldowns()
        prune_quote_caches()
    except Exception:
        log.exception("Ошибка обслуживания кэшей")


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


UNKNOWN_COMMAND_PREFIXES = ("!", "/")
_KNOWN_COMMAND_NAMES: set[str] | None = None
_COMMAND_NAME_INDEX: tuple[tuple[str, ...], dict[str, str]] | None = None
_COMMAND_CATALOG_CACHE: list[dict[str, Any]] | None = None
_HELP_PAGES_CACHE: list[tuple[str, list[tuple[str, str, str, str]]]] | None = None


def refresh_command_caches() -> None:
    """Сбрасывает кэши списков команд (после регистрации/синхронизации команд)."""
    global _KNOWN_COMMAND_NAMES, _COMMAND_NAME_INDEX, _COMMAND_CATALOG_CACHE, _HELP_PAGES_CACHE
    _KNOWN_COMMAND_NAMES = None
    _COMMAND_NAME_INDEX = None
    _COMMAND_CATALOG_CACHE = None
    _HELP_PAGES_CACHE = None


def known_command_names() -> set[str]:
    global _KNOWN_COMMAND_NAMES
    if _KNOWN_COMMAND_NAMES is None:
        names = {cmd.name.casefold() for cmd in bot.commands}
        for cmd in bot.tree.get_commands():
            names.add(cmd.name.casefold())
        _KNOWN_COMMAND_NAMES = names
    return _KNOWN_COMMAND_NAMES


def command_name_index() -> tuple[tuple[str, ...], dict[str, str]]:
    global _COMMAND_NAME_INDEX
    if _COMMAND_NAME_INDEX is None:
        names = tuple(sorted({cmd.name for cmd in bot.commands}))
        _COMMAND_NAME_INDEX = (names, {n.casefold(): n for n in names})
    return _COMMAND_NAME_INDEX


def suggest_command_name(name: str) -> str | None:
    key = name.strip().casefold()
    if not key:
        return None
    names, folded = command_name_index()
    if key in folded:
        return None
    # укороченная команда — начало существующей
    prefix_matches = [n for n in names if n.casefold().startswith(key)]
    if len(key) >= 2 and prefix_matches:
        prefix_matches.sort(key=lambda n: (len(n), n))
        return prefix_matches[0]
    # небольшая опечатка
    close = difflib.get_close_matches(key, list(folded.keys()), n=1, cutoff=0.6)
    if close:
        return folded[close[0]]
    return None


def parse_command_token(content: str) -> tuple[str, str] | None:
    """Возвращает (префикс, имя_команды) или None."""
    text = (content or "").strip()
    if not text or text[0] not in UNKNOWN_COMMAND_PREFIXES:
        return None
    prefix = text[0]
    rest = text[1:].strip()
    if not rest:
        return None
    name = rest.split()[0]
    if not re.search(r"[A-Za-zА-Яа-яЁё0-9]", name):
        return None
    return prefix, name


def build_unknown_command_reply(content: str, parsed: tuple[str, str] | None = None) -> str | None:
    token = parsed if parsed is not None else parse_command_token(content)
    if token is None:
        return None
    prefix, name = token
    key = name.casefold()
    if key in known_command_names():
        return None
    suggestion = suggest_command_name(key)
    lines = [f"❓ Неизвестная команда: **{prefix}{name}**"]
    if suggestion:
        lines.append(f"💡 Возможно, вы имели в виду: **{prefix}{suggestion}**")
    lines.append("📖 Чтобы узнать все команды, напиши **!команды**")
    return "\n".join(lines)


async def delete_blocked_command_message(message: discord.Message) -> None:
    try:
        await message.delete()
    except discord.NotFound:
        pass
    except discord.Forbidden:
        log.warning(
            "Нет права «Управление сообщениями» для удаления заблокированной команды в #%s (сервер %s)",
            getattr(message.channel, "name", getattr(message.channel, "id", "?")),
            getattr(message.guild, "id", "?"),
        )
    except discord.HTTPException:
        log.debug("Не удалось удалить сообщение с заблокированной командой", exc_info=True)


@bot.event
async def on_message(message: discord.Message) -> None:
    if message.guild is None or message.author.bot:
        return

    content = message.content or ""
    parsed = parse_command_token(content)
    guild_cfg = guild_config(message.guild.id)
    # Заблокированная в этом канале команда: удаляем сообщение и не отвечаем
    if parsed is not None and parsed[1].casefold() in blocked_commands_for_channel(guild_cfg, message.channel):
        await delete_blocked_command_message(message)
        return

    if content.startswith(bot.command_prefix):
        ctx = await bot.get_context(message)
        if ctx.valid:
            await bot.invoke(ctx)
            return
        reply_text = build_unknown_command_reply(content, parsed)
        if reply_text:
            await message.reply(reply_text, allowed_mentions=discord.AllowedMentions.none())
            return
    elif content.startswith("/"):
        reply_text = build_unknown_command_reply(content, parsed)
        if reply_text:
            await message.reply(reply_text, allowed_mentions=discord.AllowedMentions.none())
            return

    rules = rules_for_channel(guild_cfg, message.channel)
    if not any(rules.values()):
        return
    reasons = moderation_reasons(message, rules)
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

    if deleted:
        asyncio.create_task(notify_author(message))
    await log_deletion(message, reasons, deleted)


def is_notice_thread_name(name: str) -> bool:
    return name == NOTICE_THREAD_NAME or name.startswith(NOTICE_THREAD_NAME + " — ")


def notice_thread_name(author: discord.abc.User) -> str:
    return f"{NOTICE_THREAD_NAME} — {author.name}"[:100]


def find_cached_notice_thread(target: discord.TextChannel, author: discord.abc.User) -> discord.Thread | None:
    key = (target.id, author.id)
    thread_id = NOTICE_THREADS.get(key)
    if thread_id is not None:
        thread = target.guild.get_thread(thread_id)
        if thread is not None:
            return thread
        NOTICE_THREADS.pop(key, None)
    name = notice_thread_name(author)
    for thread in target.threads:
        if thread.name == name and thread.owner_id == bot.user.id:
            NOTICE_THREADS[key] = thread.id
            return thread
    return None


async def find_notice_thread(target: discord.TextChannel, author: discord.abc.User) -> discord.Thread | None:
    thread = find_cached_notice_thread(target, author)
    if thread is not None:
        return thread
    name = notice_thread_name(author)
    try:
        async for old in target.archived_threads(private=True, limit=100):
            if old.name == name and old.owner_id == bot.user.id:
                NOTICE_THREADS[(target.id, author.id)] = old.id
                try:
                    return await old.edit(archived=False)
                except discord.HTTPException:
                    return old
    except discord.HTTPException:
        pass
    return None


async def create_notice_thread(target: discord.TextChannel, author: discord.abc.User) -> discord.Thread:
    thread = await target.create_thread(
        name=notice_thread_name(author),
        type=discord.ChannelType.private_thread,
        invitable=False,
        auto_archive_duration=10080,
    )
    NOTICE_THREADS[(target.id, author.id)] = thread.id
    try:
        await thread.add_user(author)
    except discord.HTTPException:
        log.exception("Не удалось добавить автора в ветку уведомлений %s", thread.id)
    return thread


async def delete_notice_thread_later(
    thread: discord.Thread,
    key: tuple[int, int],
    generation: int,
) -> None:
    try:
        await asyncio.sleep(NOTICE_LIFETIME)
    except asyncio.CancelledError:
        return
    if NOTICE_THREAD_GENERATIONS.get(key) != generation:
        return
    try:
        await thread.delete()
        log.info("Ветка уведомлений %s удалена через %.0f с", thread.id, NOTICE_LIFETIME)
    except discord.NotFound:
        pass
    except discord.HTTPException:
        log.exception("Не удалось удалить ветку уведомлений %s", thread.id)
    finally:
        if NOTICE_THREADS.get(key) == thread.id:
            NOTICE_THREADS.pop(key, None)
            NOTICE_THREAD_GENERATIONS.pop(key, None)
            NOTICE_LOCKS.pop(key, None)
        if NOTICE_DELETE_TASKS.get(key) is asyncio.current_task():
            NOTICE_DELETE_TASKS.pop(key, None)


def schedule_notice_thread_deletion(thread: discord.Thread, key: tuple[int, int]) -> None:
    generation = NOTICE_THREAD_GENERATIONS.get(key, 0) + 1
    NOTICE_THREAD_GENERATIONS[key] = generation
    previous = NOTICE_DELETE_TASKS.pop(key, None)
    if previous is not None and not previous.done():
        previous.cancel()
    NOTICE_DELETE_TASKS[key] = asyncio.create_task(delete_notice_thread_later(thread, key, generation))


async def notify_author(message: discord.Message) -> None:
    channel = message.channel
    author = message.author
    target: Any = channel.parent if isinstance(channel, discord.Thread) else channel
    if isinstance(target, discord.TextChannel):
        key = (target.id, author.id)
        lock = NOTICE_LOCKS.setdefault(key, asyncio.Lock())
        async with lock:
            thread = await find_notice_thread(target, author)
            if thread is None:
                try:
                    thread = await create_notice_thread(target, author)
                except discord.HTTPException:
                    log.exception("Не удалось создать ветку уведомлений в #%s", target.name)
                    thread = None
            if thread is not None:
                try:
                    if thread.archived:
                        thread = await thread.edit(archived=False)
                    await thread.send(FORBIDDEN_REPLY)
                    schedule_notice_thread_deletion(thread, key)
                    return
                except discord.Forbidden:
                    log.warning("Нет прав писать в ветку уведомлений %s", thread.id)
                except discord.HTTPException:
                    log.exception("Не удалось отправить уведомление в ветку %s", thread.id)
                return
    if not hasattr(channel, "send"):
        return
    try:
        await channel.send(
            FORBIDDEN_REPLY,
            allowed_mentions=discord.AllowedMentions(users=[author], replied_user=False),
            delete_after=NOTICE_LIFETIME,
        )
    except discord.HTTPException:
        log.exception("Не удалось отправить уведомление в #%s", getattr(channel, "name", channel.id))


async def cleanup_legacy_notice_threads() -> None:
    me = bot.user
    if me is None:
        return
    for guild in bot.guilds:
        for channel in guild.text_channels:
            stale: list[discord.Thread] = []
            for thread in channel.threads:
                if is_notice_thread_name(thread.name) and thread.owner_id == me.id:
                    stale.append(thread)
            try:
                async for old in channel.archived_threads(private=True, limit=100):
                    if is_notice_thread_name(old.name) and old.owner_id == me.id:
                        stale.append(old)
            except discord.HTTPException:
                pass
            for thread in stale:
                try:
                    await thread.delete()
                    log.info("Удалена старая ветка уведомлений %s в #%s", thread.id, channel.name)
                except discord.NotFound:
                    pass
                except discord.HTTPException:
                    log.exception("Не удалось удалить старую ветку уведомлений %s", thread.id)


COMMAND_COOLDOWNS: dict[tuple[int, int, str], float] = {}
COOLDOWNS_SHA: str | None = None
COOLDOWNS_DIRTY = False
COOLDOWNS_VERSION = 0
COOLDOWNS_LOADED = not REMOTE


def command_cooldown_key(guild: discord.Guild | None, user_id: int, command_name: str) -> tuple[int, int, str]:
    return (guild.id if guild is not None else 0, user_id, command_name.casefold())


def normalize_command_cooldowns(raw: Any) -> dict[tuple[int, int, str], float]:
    out: dict[tuple[int, int, str], float] = {}
    if not isinstance(raw, dict):
        return out
    now = time.time()
    for gid_raw, users in raw.items():
        gid = _to_int(gid_raw)
        if gid is None or not isinstance(users, dict):
            continue
        for uid_raw, cmds in users.items():
            uid = _to_int(uid_raw)
            if uid is None or not isinstance(cmds, dict):
                continue
            for name, deadline_raw in cmds.items():
                try:
                    deadline = float(deadline_raw)
                except (TypeError, ValueError):
                    continue
                if not math.isfinite(deadline) or deadline <= now:
                    continue
                command_name = str(name).strip().casefold()
                if command_name:
                    out[(gid, uid, command_name)] = deadline
    return out


def command_cooldowns_to_dict() -> dict[str, dict[str, dict[str, float]]]:
    out: dict[str, dict[str, dict[str, float]]] = {}
    now = time.time()
    for (gid, uid, name), deadline in COMMAND_COOLDOWNS.items():
        if deadline <= now:
            continue
        out.setdefault(str(gid), {}).setdefault(str(uid), {})[name] = round(deadline, 3)
    return out


def load_local_command_cooldowns() -> None:
    COMMAND_COOLDOWNS.clear()
    try:
        if not COOLDOWNS_LOCAL_PATH.exists():
            return
        data = json.loads(COOLDOWNS_LOCAL_PATH.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        log.warning("Не удалось прочитать %s, кулдауны начинаю с пустых", COOLDOWNS_LOCAL_PATH)
        return
    COMMAND_COOLDOWNS.update(normalize_command_cooldowns(data))


def save_local_command_cooldowns() -> bool:
    if REMOTE:
        return False
    try:
        COOLDOWNS_LOCAL_PATH.parent.mkdir(parents=True, exist_ok=True)
        tmp = COOLDOWNS_LOCAL_PATH.with_suffix(".tmp")
        tmp.write_text(json.dumps(command_cooldowns_to_dict(), ensure_ascii=False, indent=2), encoding="utf-8")
        tmp.replace(COOLDOWNS_LOCAL_PATH)
        return True
    except OSError:
        log.exception("Не удалось сохранить локальные кулдауны в %s", COOLDOWNS_LOCAL_PATH)
        return False


def mark_cooldowns_dirty() -> None:
    global COOLDOWNS_DIRTY, COOLDOWNS_VERSION
    COOLDOWNS_DIRTY = True
    COOLDOWNS_VERSION += 1
    if not REMOTE and save_local_command_cooldowns():
        COOLDOWNS_DIRTY = False


async def load_command_cooldowns_remote() -> None:
    global COOLDOWNS_SHA, COOLDOWNS_LOADED
    if bot.store is None:
        return
    try:
        text, sha, _etag, _not_modified = await bot.store.get_file(COOLDOWNS_PATH)
    except Exception:
        log.exception("Не удалось прочитать %s из GitHub", COOLDOWNS_PATH)
        return
    COOLDOWNS_SHA = sha
    if text:
        try:
            data = json.loads(text)
        except json.JSONDecodeError:
            log.error("%s содержит некорректный JSON — оставляю текущие кулдауны", COOLDOWNS_PATH)
            return
        COMMAND_COOLDOWNS.clear()
        COMMAND_COOLDOWNS.update(normalize_command_cooldowns(data))
    COOLDOWNS_LOADED = True
    log.info("Кулдауны загружены (активных: %d)", len(COMMAND_COOLDOWNS))


async def save_command_cooldowns_remote(force: bool = False) -> bool:
    global COOLDOWNS_SHA, COOLDOWNS_DIRTY
    if bot.store is None or not COOLDOWNS_LOADED:
        return False
    if not COOLDOWNS_DIRTY and not force:
        return True
    version = COOLDOWNS_VERSION
    text = json.dumps(command_cooldowns_to_dict(), ensure_ascii=False, sort_keys=True, indent=2) + "\n"
    for _attempt in range(2):
        try:
            ok = await bot.store.put_file(COOLDOWNS_PATH, text, "Обновление кулдаунов команд", COOLDOWNS_SHA)
        except Exception:
            log.exception("Не удалось сохранить кулдауны в GitHub")
            return False
        if ok:
            if COOLDOWNS_VERSION == version:
                COOLDOWNS_DIRTY = False
            try:
                _text, sha, _etag, _not_modified = await bot.store.get_file(COOLDOWNS_PATH)
                COOLDOWNS_SHA = sha
            except Exception:
                pass
            return True
        try:
            _text, sha, _etag, _not_modified = await bot.store.get_file(COOLDOWNS_PATH)
            COOLDOWNS_SHA = sha
        except Exception:
            return False
    return False


@tasks.loop(seconds=BALANCES_SAVE_SECONDS)
async def cooldowns_save_loop() -> None:
    global COOLDOWNS_DIRTY
    try:
        if not COOLDOWNS_LOADED:
            if REMOTE:
                await load_command_cooldowns_remote()
            return
        prune_expired_cooldowns()
        if COOLDOWNS_DIRTY:
            if REMOTE:
                await save_command_cooldowns_remote()
            elif save_local_command_cooldowns():
                COOLDOWNS_DIRTY = False
    except Exception:
        log.exception("Ошибка сохранения кулдаунов")


def cooldown_remaining(guild: discord.Guild | None, user_id: int, command_name: str, now: float) -> float:
    key = command_cooldown_key(guild, user_id, command_name)
    deadline = COMMAND_COOLDOWNS.get(key)
    if deadline is None:
        return 0.0
    if deadline <= now:
        COMMAND_COOLDOWNS.pop(key, None)
        return 0.0
    return deadline - now


def prune_expired_cooldowns() -> None:
    if not COMMAND_COOLDOWNS:
        return
    now = time.time()
    expired = [key for key, deadline in COMMAND_COOLDOWNS.items() if deadline <= now]
    if not expired:
        return
    for key in expired:
        COMMAND_COOLDOWNS.pop(key, None)
    mark_cooldowns_dirty()


def format_cooldown_left(seconds: float) -> str:
    total = max(1, math.ceil(seconds))
    if total < 60:
        return f"{total} сек"
    minutes, secs = divmod(total, 60)
    if minutes < 60:
        return f"{minutes} мин" + (f" {secs} сек" if secs else "")
    hours, minutes = divmod(minutes, 60)
    return f"{hours} ч {minutes} мин"


def fmt_cooldown_value(seconds: float) -> str:
    seconds = round(seconds, 1)
    if float(seconds).is_integer():
        return str(int(seconds))
    return f"{seconds:.1f}".replace(".", ",")


async def check_command_cooldown(ctx: commands.Context) -> bool:
    command = getattr(ctx, "command", None)
    guild = getattr(ctx, "guild", None)
    user = getattr(ctx, "author", None)
    if command is None or guild is None or user is None:
        return True
    if getattr(user, "bot", False):
        return True
    try:
        seconds = cooldown_get(guild_config(guild.id), command.qualified_name)
    except Exception:
        log.exception("Не удалось прочитать кулдаун команды %s", command.qualified_name)
        return True
    if seconds <= 0:
        return True
    now = time.time()
    left = cooldown_remaining(guild, user.id, command.qualified_name, now)
    if left > 0:
        text = f"⏳ Команда на кулдауне — попробуй через {format_cooldown_left(left)}."
        interaction = getattr(ctx, "interaction", None)
        if interaction is not None:
            try:
                await interaction.response.send_message(text, ephemeral=True)
            except discord.HTTPException:
                pass
        else:
            try:
                await ctx.reply(text, mention_author=False, delete_after=5.0)
            except discord.HTTPException:
                pass
        return False
    COMMAND_COOLDOWNS[command_cooldown_key(guild, user.id, command.qualified_name)] = now + seconds
    mark_cooldowns_dirty()
    return True


if not REMOTE:
    load_local_command_cooldowns()

bot.add_check(check_command_cooldown, call_once=True)


async def check_blocked_interaction(interaction: discord.Interaction) -> bool:
    """Слэш-команды в заблокированном для канала списке молча не выполняются."""
    guild = getattr(interaction, "guild", None)
    channel = getattr(interaction, "channel", None)
    if guild is None or channel is None:
        return True
    cmd = getattr(interaction, "command", None)
    name = getattr(cmd, "qualified_name", None) or getattr(cmd, "name", None)
    if not name:
        return True
    try:
        blocked = blocked_commands_for_channel(guild_config(guild.id), channel)
    except Exception:
        return True
    if name.casefold() in blocked:
        log.info(
            "Команда /%s заблокирована в канале %s (сервер %s) — не отвечаю",
            name, getattr(channel, "id", "?"), guild.id,
        )
        return False
    return True


bot.tree.interaction_check = check_blocked_interaction


async def say_hi(ctx: commands.Context) -> None:
    await ctx.reply(pick_hi_reply(), embed=image_embed("privet"))


@bot.hybrid_command(name="привет", description="Поздороваться")
async def privet(ctx: commands.Context) -> None:
    await say_hi(ctx)


def pick_random_member(guild: discord.Guild) -> discord.Member | None:
    candidates = [member for member in guild.members if not member.bot]
    if not candidates:
        return None
    return random.choice(candidates)


async def say_who(ctx: commands.Context, phrase: str = "") -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    member = pick_random_member(ctx.guild)
    if member is None:
        await ctx.reply("Не нашёл участников на сервере.")
        return
    text = phrase.strip()[:1800]
    name = discord.utils.escape_markdown(getattr(member, "display_name", None) or member.name)
    label = f"__**{name}**__"
    answer = f"{label} - {text}" if text else label
    await ctx.reply(answer, embed=image_embed("kto"), allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="кто", description="Выбрать случайного участника сервера")
async def kto(ctx: commands.Context, *, phrase: str = "") -> None:
    await say_who(ctx, phrase)


async def say_im(ctx: commands.Context, phrase: str = "") -> None:
    text = phrase.strip()[:1800]
    percent = random.randint(1, 100)
    answer = f"{ctx.author.mention} {text} - на {percent}%" if text else f"{ctx.author.mention} - на {percent}%"
    await ctx.reply(answer, embed=image_embed("ya"))


@bot.hybrid_command(name="я", description="Случайный процент")
async def ya(ctx: commands.Context, *, phrase: str = "") -> None:
    await say_im(ctx, phrase)


QUOTE_SCAN_LIMIT = 300
QUOTE_DEEP_SCAN_LIMIT = 1500
QUOTE_RECENT_LIMIT = 400
QUOTE_CACHE_TTL = 120.0
QUOTE_POOL_MAX = 8


class QuoteEntry(NamedTuple):
    message_id: int
    author_id: int
    author_name: str
    created_at: datetime
    content: str


DISCORD_MD_ESCAPE_RE = re.compile(r"([\\*_~`|>])")
USER_MENTION_RE = re.compile(r"<@!?(\d+)>")
ROLE_MENTION_RE = re.compile(r"<@&(\d+)>")
CHANNEL_MENTION_RE = re.compile(r"<#(\d+)>")


def escape_discord_md(text: str) -> str:
    return DISCORD_MD_ESCAPE_RE.sub(r"\\\1", text)


def plain_mention_name(guild: discord.Guild | None, user_id: int) -> str:
    member = guild.get_member(user_id) if guild is not None else None
    if member is not None:
        return getattr(member, "display_name", None) or member.name
    return "неизвестный"


def sanitize_quote_content(content: str, guild: discord.Guild | None) -> str:
    def user_sub(match: re.Match[str]) -> str:
        return "@" + plain_mention_name(guild, int(match.group(1)))

    def role_sub(match: re.Match[str]) -> str:
        role = guild.get_role(int(match.group(1))) if guild is not None else None
        return "@" + (role.name if role is not None else "роль")

    def channel_sub(match: re.Match[str]) -> str:
        channel = guild.get_channel(int(match.group(1))) if guild is not None else None
        return "#" + (getattr(channel, "name", None) or "канал")

    content = USER_MENTION_RE.sub(user_sub, content)
    content = ROLE_MENTION_RE.sub(role_sub, content)
    content = CHANNEL_MENTION_RE.sub(channel_sub, content)
    return content


def normalize_member_query(query: str) -> str:
    text = query.strip()
    match = re.fullmatch(r"<@!?(\d+)>", text)
    if match:
        return match.group(1)
    return text.lstrip("@").strip()


def resolve_member_by_query(guild: discord.Guild, query: str) -> discord.Member | None:
    raw = query.strip()
    mention = re.fullmatch(r"<@!?(\d+)>", raw)
    if mention:
        member = guild.get_member(int(mention.group(1)))
        if member is not None:
            return member
    name = normalize_member_query(raw).casefold()
    if not name:
        return None
    for member in guild.members:
        if member.bot:
            continue
        names = {
            member.name.casefold(),
            member.display_name.casefold(),
            str(member).casefold(),
        }
        if name in names:
            return member
    return None


def quote_channels(guild: discord.Guild) -> list[discord.TextChannel]:
    me = guild.me
    if me is None:
        return []
    channels = []
    for channel in guild.text_channels:
        perms = channel.permissions_for(me)
        if perms.read_messages and perms.read_message_history:
            channels.append(channel)
    return channels


class QuotePool:
    def __init__(self) -> None:
        self.items: list[QuoteEntry] = []
        self.fetched_at = 0.0


QUOTE_POOLS: dict[tuple[Any, ...], QuotePool] = {}
QUOTE_RECENT: dict[tuple[Any, ...], deque[int]] = {}
QUOTE_LOCKS: dict[tuple[Any, ...], asyncio.Lock] = {}


def is_quote_message(message: discord.Message) -> bool:
    if message.author.bot:
        return False
    if message.type not in (discord.MessageType.default, discord.MessageType.reply):
        return False
    content = (message.content or "").strip()
    return bool(content) and not content.startswith(bot.command_prefix)


def quote_from_message(message: discord.Message) -> QuoteEntry:
    content = (message.content or "").strip()
    author = message.author
    display_name = getattr(author, "display_name", None) or getattr(author, "name", str(author))
    return QuoteEntry(message.id, author.id, display_name, message.created_at, content)


async def fetch_quote_entries(
    guild: discord.Guild,
    target: discord.Member | None,
    limit: int,
) -> list[QuoteEntry]:
    channels = quote_channels(guild)

    async def scan(channel: discord.TextChannel) -> list[QuoteEntry]:
        found: list[QuoteEntry] = []
        try:
            async for message in channel.history(limit=limit):
                if target is not None and message.author.id != target.id:
                    continue
                if is_quote_message(message):
                    found.append(quote_from_message(message))
        except (discord.Forbidden, discord.HTTPException):
            return []
        return found

    parts = await asyncio.gather(*(scan(channel) for channel in channels))
    return [entry for part in parts for entry in part]


async def quote_entries(guild: discord.Guild, target: discord.Member | None) -> list[QuoteEntry]:
    key: tuple[Any, ...] = (guild.id, target.id if target is not None else None)
    now = asyncio.get_running_loop().time()
    pool = QUOTE_POOLS.get(key)
    if pool is not None and now - pool.fetched_at < QUOTE_CACHE_TTL:
        return pool.items
    lock = QUOTE_LOCKS.setdefault(key, asyncio.Lock())
    async with lock:
        now = asyncio.get_running_loop().time()
        pool = QUOTE_POOLS.get(key)
        if pool is not None and now - pool.fetched_at < QUOTE_CACHE_TTL:
            return pool.items
        entries = await fetch_quote_entries(guild, target, QUOTE_SCAN_LIMIT)
        if not entries and target is not None:
            entries = await fetch_quote_entries(guild, target, QUOTE_DEEP_SCAN_LIMIT)
        pool = QuotePool()
        pool.items = entries
        pool.fetched_at = now
        if len(QUOTE_POOLS) >= QUOTE_POOL_MAX:
            oldest_key = min(QUOTE_POOLS, key=lambda k: QUOTE_POOLS[k].fetched_at)
            QUOTE_POOLS.pop(oldest_key, None)
        QUOTE_POOLS[key] = pool
        return entries


def prune_quote_caches(now: float | None = None) -> None:
    loop_time = now if now is not None else asyncio.get_running_loop().time()
    stale = [k for k, pool in QUOTE_POOLS.items() if loop_time - pool.fetched_at > QUOTE_CACHE_TTL * 2]
    for key in stale:
        QUOTE_POOLS.pop(key, None)
        QUOTE_RECENT.pop(key, None)


def choose_unrepeated(candidates: list[QuoteEntry], recent: deque[int]) -> QuoteEntry | None:
    if not candidates:
        return None
    if len(candidates) == 1:
        return candidates[0]
    keep = min(QUOTE_RECENT_LIMIT, len(candidates) - 1)
    recent_ids = set(recent)
    available = [entry for entry in candidates if entry.message_id not in recent_ids]
    if not available:
        last = recent[-1] if recent else None
        recent.clear()
        if last is not None:
            recent.append(last)
        available = [entry for entry in candidates if entry.message_id != last] or list(candidates)
    chosen = random.choice(available)
    recent.append(chosen.message_id)
    while len(recent) > keep:
        recent.popleft()
    return chosen


async def pick_random_quote(guild: discord.Guild, target: discord.Member | None) -> QuoteEntry | None:
    entries = await quote_entries(guild, target)
    if not entries:
        return None
    key: tuple[Any, ...] = (guild.id, target.id if target is not None else None)
    recent = QUOTE_RECENT.setdefault(key, deque())
    return choose_unrepeated(entries, recent)


def format_quote(entry: QuoteEntry, guild: discord.Guild | None = None) -> str:
    date_text = entry.created_at.strftime("%d.%m.%Y")
    name = escape_discord_md(entry.author_name)
    content = sanitize_quote_content(entry.content, guild)
    return f"{date_text} __**{name}**__ - {content}"


async def say_quote(ctx: commands.Context, who: str = "") -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    guild: discord.Guild = ctx.guild
    target: discord.Member | None = None
    query = normalize_member_query(who)
    if query:
        target = resolve_member_by_query(guild, who)
        if target is None:
            await ctx.reply(f"Не нашёл участника «{query[:100]}» на сервере.")
            return
    channels = quote_channels(guild)
    if not channels:
        await ctx.reply("У бота нет доступа к чтению сообщений на сервере.")
        return
    await ctx.defer()
    try:
        entry = await pick_random_quote(guild, target)
    except Exception:
        log.exception("Ошибка сбора цитат")
        await ctx.send("Не получилось собрать цитаты, попробуй позже.")
        return
    if entry is None:
        if target is not None:
            name = escape_discord_md(getattr(target, "display_name", None) or target.name)
            await ctx.send(
                f"У участника __**{name}**__ не нашлось цитат.",
                allowed_mentions=discord.AllowedMentions.none(),
            )
        else:
            await ctx.send("Цитат пока нет.")
        return
    await ctx.send(
        format_quote(entry, guild)[:2000],
        embed=image_embed("citata"),
        allowed_mentions=discord.AllowedMentions.none(),
    )


@bot.hybrid_command(name="цитата", description="Случайная цитата с сервера")
@app_commands.describe(who="Ник или @упоминание участника (необязательно)")
async def citata(ctx: commands.Context, *, who: str = "") -> None:
    await say_quote(ctx, who)


PREDICTIONS_BAD: tuple[str, ...] = (
    "Ты будешь до конца жизни искать зарядку от телефона, а найдёшь только хуй в розетке 🔌😂",
    "Ты станешь самым известным лохом района, и тебе даже памятник поставят из говна 🗿💩",
    "У тебя будет такая короткая память, что ты забудешь, что уже прочитал это предсказание, рыбка ебаная 🐟🧠",
    "Ты станешь звездой тиктока, но только среди тараканов в общаге, бля 🪳📱",
    "У тебя будет вечный насморк, и ты будешь шмыгать носом на каждом свидании, сопливый хуй 🤧💔",
    "Ты будешь падать с кровати каждое утро, пока не научишься спать как нормальный человек, дебил, блядь 🛏️🤕",
    "Ты станешь обладателем самого громкого пука в общественном транспорте, и это увидят все, обосраться можно, бля 🚌💨",
    "Ты станешь обладателем самого уродливого почерка, и никто не поймёт, что ты там накалякал, курица ебучая 🖊️🤪",
    "У тебя будет пустой холодильник и полная голова мыслей о том, как бы пожрать чужое, нищеброд хуев 🍕👀",
    "Ты будешь тупить в очереди 20 минут, чтобы купить просроченный сырок, засранец 🧀🤡",
    "Ты станешь тем самым другом, который всегда приходит без денег и с фразой «дай сотку», халявщик хуев 💸🙄",
    "У тебя будет такая кривая рожа на фотках, что даже мамка удалит твой портрет из рамки, страшилище ебаное 📸😭",
    "Ты станешь человеком, который путает «ложить» и «класть» до самой смерти, и тебя будут поправлять даже дети, двоечник хуев 📚🤦",
    "У тебя будет вечно лагать интернет именно в тот момент, когда ты почти выиграл катку, блядский интернет 🎮📉",
    "Ты будешь смеяться с шутки, которую не понял, чтобы не выглядеть дебилом, и все это заметят, лошара 😬👀",
    "Ты станешь единственным, кто поверит рекламе «заработай миллион за час», и потеряешь последние 50 рублей, лохушка хуева 💰🤡",
    "У тебя будет будильник, который ты станешь выключать во сне, а потом проспишь важную встречу, соня ебаная ⏰😴",
    "Ты будешь всю жизнь залипать на рекламу скутеров, но так и не купишь себе нормальный велик, жмот ебаный 🛴🤡",
    "Ты станешь тем, кто в кино громко шепчет весь сюжет, и тебя выведут охранники, заёбыш 🎬🗣️",
    "Ты будешь судорожно искать в карманах проездной, когда контролёр уже рядом, и найдёшь там только семечку, безбилетник хуев 🌻😅",
    "Ты станешь известен как человек, который сел не на тот автобус и уехал в ебеня, растяпа бля 🚌🌲",
    "Ты будешь плакать в подушку из-за того, что в игре тебя обманул школьник, нытик хуев 🎮😭",
    "Ты станешь обладателем голоса, который будет дропаться в самый пафосный момент, пискля ебаная 🎤😆",
    "У тебя будет вечный беспорядок в комнате, и ты будешь искать зарядку на ощупь, как слепой крот, свинюшник хуев 🧦🔦",
    "Ты будешь вечно забывать пароль от аккаунта и менять его на такой же, но с другой цифрой, склеротик блядь 🔐🤦",
    "У тебя будет вечная жаба, которая задушит даже твои самые мелкие порывы сделать что-то полезное, жмот поганый, бля 🐸💸",
    "У тебя будет вечно грязная машина, которую будешь мыть раз в год, и то под дождём, свинтус хуев 🚗🌧️",
    "Ты будешь всю жизнь путать лево и право, и из-за этого даже навигатор заблудится, дурень ебаный 🗺️🤪",
    "Ты станешь тем, кто на корпоративе позвонит бывшему и опозорится на весь город, дурень пьяный в жопу 📞🥴",
    "У тебя будет такой кривой прикус, что брекеты испугаются и уедут в другую сторону, крокодил ебучий 🦷😬",
    "Ты будешь вечно путать имена новых знакомых и спалишься, назвав девушку мужиком, идиот бля 😅🙈",
    "Ты станешь обладателем самого неуклюжего тела, и будешь ронять всё, до чего дотронешься, слон ебучий в посудной лавке 🤸💥",
    "Ты станешь тем, кто орёт в голосовой чат «да я тебя сейчас убью», а сам даже мышь не поднимешь, диванный воин хуев 🎧🗣️",
    "У тебя будет такой узкий кругозор, что ты будешь думать, что солнце вращается вокруг твоего дивана, тупица ебаная 🛋️🌍",
    "Ты будешь вечно хотеть в туалет именно в самый неподходящий момент, и ничего не сможешь с этим сделать, обделаешься, бля 🚽😰",
    "Ты станешь объектом насмешек всего двора за свою манеру танцевать, как половая тряпка, неумеха хуева 🕺🧹",
    "У тебя будет вечная проблема с техникой: всё, что ты возьмёшь в руки, сломается через минуту, проклятый хуй 🛠️💀",
    "Ты станешь обладателем самого странного хобби — собирать чеки из пятёрочки, и будешь этим гордиться, ебанутый хуй 🧾😅",
    "У тебя будет одна извилина, и по ней будет ходить лишь одна мысль: «пожрать и поспать», бля, тупой пиздец 🧠🍔",
    "Ты станешь самым медленным бегуном в классе, и тебя обгонит даже сонный учитель физкультуры, черепаха ебучая 🏃🐢",
    "У тебя будет аллергия на всё самое вкусное, кроме гречки, невезучий ты пиздюк 🍲🤧",
    "Ты будешь мечтать о тачке, а ездить на самокате с одной сломанной ручкой, нищеброд хуев 🛴😭",
    "Ты станешь человеком, который в 30 лет не умеет завязывать шнурки нормально, рукожопик 🪢🤪",
    "У тебя будет такой скрипучий матрас, что даже соседи снизу будут знать, когда ты просто поворачиваешься, бля 🛏️🔊",
    "Ты станешь обладателем самого неудачного ника, и его уже никто не даст сменить, лошара 😂🏷️",
    "Ты будешь видеть один и тот же сон, где забыл штаны, и это станет твоим личным адом, придурок ебучий 👖😱",
    "Ты станешь тем, кто ставит на паузу фильм, чтобы спросить «а что происходит?», и переспрашивает каждые 5 минут, тупанул, бля 🤨📺",
    "У тебя будет голова, в которую никогда не приходят умные мысли, зато приходят только идеи пожрать, оболтус хуев 🍔🧠",
    "Ты станешь тем, кто ржёт с собственных шуток, пока остальные сидят с каменными лицами, петросян хуев 😂🗿",
    "У тебя будет такой громкий храп, что тебя даже тараканы эвакуируются из квартиры, бля 🛌🪳",
    "Ты станешь знаменит тем, что заказал себе еду и забыл дома кошелёк, тормоз ебаный 🍔😳",
    "Ты будешь бегать за автобусом и махать ему вслед, как дурачок, и он будет уезжать всё громче, бля 🚌🏃",
    "Ты станешь тем, кто в чате напишет «понял», а потом спросит «а что там было?», тупень бля 🧠😵",
    "Ты станешь обладателем самого тухлого прикола, который будет смешон только твоей бабушке, шутник хуев 👵🤣",
    "Ты станешь человеком, который говорит «я сейчас быстро» и возвращается через 4 часа, копушка ебаная 🐌😅",
    "Ты будешь искать очки, которые у тебя на лбу, и злиться на весь мир, дурачок ебаный 👓🤡",
    "Ты станешь тем, кто подпишется на все сомнительные каналы и потом будет ныть, что телефон тормозит, лох 📲🤪",
    "У тебя будет вечная ломка от того, что ты забыл посмотреть любимый сериал до конца, зануда хуев 📺😩",
    "Ты станешь обладателем кривых рук, и даже кран у тебя потечёт в первый же день ремонта, рукожоп 🚰🤦",
    "Ты будешь орать «я не толстый, я кость широкая», жуя пятый бутерброд, обжора ебаный 🥪🐷",
    "Ты станешь чемпионом мира по поиску отмазок, ленивый хуй 🏆🛋️",
    "У тебя будет такая лень, что ты даже эту команду не дочитаешь до конца, ленивая жопа 😴💤",
    "Ты будешь рассказывать всем, что раньше было лучше, а сам проспишь всю жизнь, старый пиздюк 👴🙄",
    "У тебя будет такая лень готовить, что ты будешь жрать сухой Доширак прямо из пакета, свинья ебаная 🍜🐷",
    "Ты будешь рассказывать всем, как круто жить без интернета, сидя в интернете, лицемер хуев 🕸️🤥",
    "Ты станешь тем, у кого в голове всегда играет одна и та же песня, заебавший всех нахуй 🎵🤪",
    "У тебя будет такой кривой почерк, что даже аптекарь пошлёт тебя нахуй, доктор хуев 📝😡",
    "Ты будешь залипать в телефоне вместо сна и потом весь день ходить как зомби, сонный ебанат 📱🧟",
    "Ты станешь звездой дворового чата, где все тебя терпят, но вслух не говорят, бля ✨💬",
    "У тебя будет такой громкий голос, что тебя будут слышать за стеной, горлопан хуев 📢🤫",
    "Ты будешь каждый раз покупать новую зарядку, потому что старую уже съел твой кот, растяпа бля 🔌🐱",
    "Ты станешь человеком, который в лифте говорит «поехали», как будто управляет, долбоёб 🛗🤦",
    "У тебя будет привычка отвечать «а?» на всё, даже когда слышал, тормоз ебучий 👂🤔",
    "Ты будешь в очереди за пивом обсуждать политику и считать себя умнее всех, диванный хуй 🍺🗿",
    "Ты станешь обладателем самого громкого звонка на телефоне, и он зазвонит в самый неудобный момент, бля 📱🔔",
    "У тебя будет такой кривой смех, что тебя будут стесняться звать в компании, ржущий хуй 😂😬",
    "Ты будешь искать вайфай по всему кафе и спрашивать пароль у уборщицы, безденежный хуй 📶🧹",
    "Ты станешь тем, кто ест пельмени в час ночи и потом жалуется на изжогу, обжора бля 🥟🔥",
    "У тебя будет такая тупая улыбка на фотках, что их даже в семейный альбом не возьмут, кривляка хуева 📸🤪",
    "Ты будешь вечно говорить «щас быстро», а потом исчезать на полдня, козёл ебучий ⏱️🐐",
    "Ты станешь известен как человек, который проигрывает в карты даже самому себе, лох ебаный 🃏🤡",
    "У тебя будет такая лень чистить зубы, что стоматолог застрелится, свинья ебаная 🦷🤢",
    "Ты будешь залипать на чужие сторис и завидовать, сидя на дырявом диване, завистливый хуй 📱🛋️",
    "Ты станешь тем, кто на всех праздниках танцует как припадочный, позорище хуево 💃🤦",
    "У тебя будет вечно пустой холодильник и полная голова глупых идей, пустоголовый пиздюк 🧠🍽️",
    "Ты будешь жаловаться на судьбу, лёжа на диване, пока другие работают, нытик ебучий 😩🛋️",
    "Ты станешь обладателем самого громкого храпа на весь дом, и соседи будут стучать по трубам, бля 😴🔨",
    "У тебя будет такая дырявая память, что ты будешь переспрашивать одно и то же по пять раз, склеротик хуев 🧠🗑️",
    "Ты будешь вечно попадать в неловкие ситуации и винить во всём кого угодно, косой хуй 🙈🤷",
    "Ты станешь звездой, но только в своих мечтах, а в реальности останешься тем же лохом, бля 💭🤡",
)

PREDICTIONS_GOOD: tuple[str, ...] = (
    "Ты станешь таким богатым, что будешь закусывать доширак красной икрой, хитрый жук ебаный 💰🐟",
    "У тебя будет такая удача, что все обалдеют, но ты не зазнавайся, бля 😂🍀",
    "Ты будешь просыпаться с улыбкой, даже если будильник — сука, ведь тебя ждёт что-то охуенное ☀️😎",
    "Ты станешь звездой, но только в кругу своих, и там тебя все будут любить, чёрт тебя дери, бля 💫🤗",
    "У тебя будет столько денег, что ты наконец закроешь долги и купишь себе нормальную шаурму, бля буду 🌯💸",
    "Ты будешь таким везучим, что найдёшь 100 рублей в кармане куртки, которую не носил год, счастливый пиздюк 🪙😁",
    "Ты станешь настолько крутым, что даже лень твоя будет работать на тебя, хитрый сукин сын 😎🛋️",
    "У тебя будет охрененно охуенный день, когда всё будет получаться, даже то, что ты планировал запороть, везучий ты сукин сын 🤘🔥",
    "Ты будешь жить так, что соседи будут завидовать и тихо ненавидеть, но всё равно здороваться, везучий ты гад ебучий 🏡😏",
    "Ты станешь человеком, который наконец-то выспится и скажет «да ну нахуй, так можно было», молодец, бля 😴🌙",
)

PREDICTION_BAD_CHANCE = 0.9


def pick_prediction() -> str:
    pool = PREDICTIONS_BAD if random.random() < PREDICTION_BAD_CHANCE else PREDICTIONS_GOOD
    return random.choice(pool)


async def say_prediction(ctx: commands.Context) -> None:
    await ctx.reply(pick_prediction(), embed=image_embed("predskazanie"), allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="предсказание", description="Случайное предсказание")
async def predskazanie(ctx: commands.Context) -> None:
    await say_prediction(ctx)


RANDOM_ANSWERS: tuple[str, ...] = ("✅ - да", "❌ - нет")


async def say_random_answer(ctx: commands.Context) -> None:
    await ctx.reply(random.choice(RANDOM_ANSWERS), embed=image_embed("random"), allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="рандом", description="Случайный ответ: да или нет")
async def random_ru(ctx: commands.Context) -> None:
    await say_random_answer(ctx)


async def say_probability(ctx: commands.Context, phrase: str = "") -> None:
    text = phrase.strip()[:1800]
    if not text:
        await ctx.reply("Напиши фразу: !вероятность что выйдет дождь")
        return
    percent = random.randint(1, 100)
    await ctx.reply(f"Вероятность ({text}) - {percent}%", embed=image_embed("veroyatnost"))


@bot.hybrid_command(name="вероятность", description="Случайная вероятность 1-100% для фразы")
@app_commands.describe(phrase="Фраза, для которой нужна вероятность")
async def veroyatnost(ctx: commands.Context, *, phrase: str = "") -> None:
    await say_probability(ctx, phrase)


CREDIT_MIN = 10
CREDIT_MAX = 100


async def say_balance(ctx: commands.Context, target_raw: str = "") -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    if not str(target_raw).strip():
        amount = balance_get(ctx.guild.id, ctx.author.id)
        await ctx.reply(
            f"🐵 Твой баланс: **{format_monkeys(amount)}**",
            embed=image_embed("balans"),
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    query = normalize_member_query(target_raw)
    if not query:
        await ctx.reply(
            "🐵 Напиши ник участника: `!бал @ник` или `!бал Ник`",
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    member = resolve_member_by_query(ctx.guild, target_raw)
    if member is None:
        await ctx.reply(
            f"🐵 Не нашёл участника «{query[:100]}» на сервере.",
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    name = discord.utils.escape_markdown(getattr(member, "display_name", None) or member.name)
    if member.bot:
        await ctx.reply(
            f"🤖 У ботов нет обезьянок — **{name}** не в игре!",
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    amount = balance_get(ctx.guild.id, member.id)
    await ctx.reply(
        f"🐵 Баланс **{name}**: **{format_monkeys(amount)}**",
        embed=image_embed("balans"),
        allowed_mentions=discord.AllowedMentions.none(),
    )


@bot.hybrid_command(name="баланс", description="Показать баланс обезьянок (свой или участника)")
@app_commands.describe(target="Ник или @упоминание участника — необязательно")
async def balans(ctx: commands.Context, *, target: str = "") -> None:
    await say_balance(ctx, target)


@bot.hybrid_command(name="бал", description="Показать баланс обезьянок (свой или участника)")
@app_commands.describe(target="Ник или @упоминание участника — необязательно")
async def bal(ctx: commands.Context, *, target: str = "") -> None:
    await say_balance(ctx, target)


async def say_credit(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    amount = random.randint(CREDIT_MIN, CREDIT_MAX)
    total = balance_add(ctx.guild.id, ctx.author.id, amount)
    await ctx.reply(
        f"🐵 Ты получил **+{format_monkeys(amount)}**! Теперь на счету: **{format_monkeys(total)}**",
        embed=image_embed("kredit"),
        allowed_mentions=discord.AllowedMentions.none(),
    )


@bot.hybrid_command(name="кредит", description="Получить от 10 до 100 обезьянок")
async def kredit(ctx: commands.Context) -> None:
    await say_credit(ctx)


def build_baltop_embed(guild: discord.Guild | None, rows: list[tuple[int, int]]) -> discord.Embed:
    embed = discord.Embed(
        title="🏆 Топ-5 — обезьянки 🐵",
        color=discord.Color.gold(),
    )
    medals = ("🥇", "🥈", "🥉", "4️⃣", "5️⃣")
    lines: list[str] = []
    for index, (user_id, amount) in enumerate(rows[:5]):
        member = guild.get_member(user_id) if guild is not None else None
        name = ""
        if member is not None:
            name = getattr(member, "display_name", None) or member.name
        else:
            name = f"участник {user_id}"
        safe_name = discord.utils.escape_markdown(name)[:32]
        lines.append(f"{medals[index]} **{safe_name}** — {format_monkeys(amount)}")
    embed.description = "\n".join(lines)
    embed.set_footer(text=f"Всего участников с обезьянками: {len(balance_top(guild.id, 100000)) if guild else 0}")
    attach_image(embed, "baltop")
    return embed


async def say_baltop(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    rows = balance_top(ctx.guild.id, 5)
    embed = build_baltop_embed(ctx.guild, rows)
    if not rows:
        embed.description = "Пока ни у кого нет обезьянок — начни с `!кредит`!"
    await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="балтоп", description="Топ-5 участников по обезьянкам")
async def baltop_ru(ctx: commands.Context) -> None:
    await say_baltop(ctx)


@bot.hybrid_command(name="баланстоп", description="Топ-5 участников по обезьянкам")
async def balanstrop_ru(ctx: commands.Context) -> None:
    await say_baltop(ctx)


HELP_COMMANDS: tuple[tuple[str, str, str, str], ...] = (
    # (команда, вариации, эмодзи, краткое описание)
    ("привет", "", "👋", "поздороваться"),
    ("кто", "", "🎯", "случайный участник"),
    ("я", "", "💯", "случайный процент"),
    ("цитата", "", "📜", "случайная цитата"),
    ("предсказание", "", "🔮", "случайное предсказание"),
    ("рандом", "", "🎲", "да или нет"),
    ("вероятность", "", "📊", "вероятность фразы"),
    ("баланс", "бал", "🐵", "баланс обезьянок"),
    ("кредит", "", "🎁", "получить 10–100 обезьянок"),
    ("работа", "работать", "💼", "заработать 100–500 обезьянок и квоту"),
    ("казино", "каз, деп", "🎰", "ставка: удвоить или проиграть"),
    ("балтоп", "баланстоп", "🏆", "топ-5 по обезьянкам"),
    ("кража", "украсть", "🥷", "украсть обезьянок у участника"),
    ("дуэль", "", "⚔️", "вызвать участника на дуэль (со ставкой или без)"),
    ("ограбление", "граба", "🦹", "ограбить банк: 2500–10000 или штраф"),
    ("перевести", "перевод, сбп, перекинуть", "💸", "перевести обезьянок (комиссия 10%)"),
    ("банк", "", "🏦", "банк: пополнить или снять электронных обезьянок"),
    ("какать", "покакать, срать, посрать", "💩", "покакать и добавить в прогресс"),
    ("топкакунов", "топкакашек, топкакашки, топсрунов, какашкитоп, срунытоп", "💩", "топ-5 по какашкам"),
    ("67", "", "🖕", "грубый мем 67"),
    ("iq", "", "🧠", "ваш IQ от 0 до 300"),
    ("порно", "порнуха", "🔞", "ссылка на порно"),
    ("дрочить", "дрочка", "💦", "дрочка: кончить и добавить в прогресс"),
    ("топдрочунов", "дрочкатопы, топдрочил", "💦", "топ-5 по дрочке"),
    ("поссать", "посать, пописать, писать, ссать, мочиться, помочиться", "💛", "поссать и добавить в прогресс"),
    ("топсыкунов", "топссыкунов, топобоссышей, топссанья, топмочи", "💛", "топ-5 по ссанью"),
    ("рыгнуть", "рыг, рыгать", "💨", "рыгнуть и добавить в прогресс"),
    ("топрыгачей", "топрыгунов, топрыгал, топрыг", "💨", "топ-5 по рыганию"),
    ("пук", "пукнуть, пукать, пуки, пердануть, пёрнуть, пернуть", "💨", "пукнуть и добавить в прогресс"),
    ("топпердунов", "топпукальщиков, топпуканов, топпуков, топпердуняр, топпердунщиков", "💨", "топ-5 по пукам"),
    ("команды", "", "📖", "список команд"),
)


HELP_PAGES: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("🎮 Развлечения", ("привет", "кто", "я", "цитата", "предсказание", "рандом", "вероятность", "iq", "67", "порно")),
    ("🐵 Валюта — обезьянки", ("баланс", "кредит", "работа", "балтоп", "кража", "дуэль", "ограбление", "перевести", "банк")),
    ("🎰 Казино, 💩 какашки и прочее", (
        "казино", "какать", "топкакунов", "дрочить", "топдрочунов", "поссать", "топсыкунов",
        "рыгнуть", "топрыгачей", "пук", "топпердунов", "команды",
    )),
)


def _help_row_line(row: tuple[str, str, str, str]) -> str:
    name, aliases, emoji, description = row
    alias_text = f" ({aliases})" if aliases else ""
    return f"{emoji} **!{name}**{alias_text} — {description}"


def help_pages() -> list[tuple[str, list[tuple[str, str, str, str]]]]:
    global _HELP_PAGES_CACHE
    if _HELP_PAGES_CACHE is not None:
        return _HELP_PAGES_CACHE
    rows_by_name = {row[0]: row for row in HELP_COMMANDS}
    used: set[str] = set()
    pages: list[tuple[str, list[tuple[str, str, str, str]]]] = []
    for title, names in HELP_PAGES:
        rows = []
        for n in names:
            row = rows_by_name.get(n)
            if row is not None and n not in used:
                rows.append(row)
                used.add(n)
        if rows:
            pages.append((title, rows))
    rest = [row for row in HELP_COMMANDS if row[0] not in used]
    if rest:
        if pages:
            title, rows = pages[-1]
            pages[-1] = (title, rows + rest)
        else:
            pages.append(("📖 Команды", rest))
    _HELP_PAGES_CACHE = pages
    return pages


def build_help_text() -> str:
    lines = ['Команды также работают через "/"', ""]
    for row in HELP_COMMANDS:
        lines.append(_help_row_line(row))
    return "\n".join(lines)


def build_help_embed(page: int = 0) -> discord.Embed:
    pages = help_pages()
    total = len(pages)
    index = max(0, min(total - 1, int(page)))
    title, rows = pages[index]
    lines = ['Команды также работают через "/"', "", f"**{title}**", ""]
    for row in rows:
        lines.append(_help_row_line(row))
    embed = discord.Embed(
        title="📖 Команды бота",
        description="\n".join(lines),
        color=discord.Color.blurple(),
    )
    embed.set_footer(text=f"Страница {index + 1} из {total} · листай кнопками")
    attach_image(embed, "komandy")
    return embed


class HelpPagesView(discord.ui.View):
    def __init__(self, author_id: int | None = None, page: int = 0) -> None:
        super().__init__(timeout=600)
        self.author_id = author_id
        self.page = page
        self.prev_button = discord.ui.Button(label="⬅ Назад", style=discord.ButtonStyle.secondary)
        self.page_button = discord.ui.Button(label="", style=discord.ButtonStyle.primary, disabled=True)
        self.next_button = discord.ui.Button(label="Вперёд ➡", style=discord.ButtonStyle.secondary)
        self.prev_button.callback = self.on_prev
        self.next_button.callback = self.on_next
        self.add_item(self.prev_button)
        self.add_item(self.page_button)
        self.add_item(self.next_button)
        self.sync()

    def sync(self) -> None:
        total = len(help_pages())
        self.page = max(0, min(total - 1, self.page))
        self.prev_button.disabled = self.page <= 0
        self.next_button.disabled = self.page >= total - 1
        self.page_button.label = f"Страница {self.page + 1} / {total}"

    async def _check_author(self, interaction: discord.Interaction) -> bool:
        if self.author_id is not None and interaction.user.id != self.author_id:
            try:
                await interaction.response.send_message("Эту справку листает тот, кто её вызвал 🙂", ephemeral=True)
            except discord.HTTPException:
                pass
            return False
        return True

    async def on_prev(self, interaction: discord.Interaction) -> None:
        if not await self._check_author(interaction):
            return
        self.page -= 1
        self.sync()
        await interaction.response.edit_message(embed=build_help_embed(self.page), view=self)

    async def on_next(self, interaction: discord.Interaction) -> None:
        if not await self._check_author(interaction):
            return
        self.page += 1
        self.sync()
        await interaction.response.edit_message(embed=build_help_embed(self.page), view=self)


async def say_help(ctx: commands.Context) -> None:
    view = HelpPagesView(getattr(ctx.author, "id", None), 0)
    await ctx.reply(embed=build_help_embed(0), view=view, allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="команды", description="Список всех команд")
async def komandy(ctx: commands.Context) -> None:
    await say_help(ctx)


CASINO_MIN_BET = 10
CASINO_MAX_BET = 100000
CASINO_WIN_CHANCE = 0.4
CASINO_POLICE_CHANCE = 0.035
CASINO_POLICE_FINE = 1000


async def say_casino(ctx: commands.Context, bet_raw: str = "") -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    cleaned = str(bet_raw).strip().replace(" ", "").replace("_", "").replace("ё", "е")
    word = cleaned.casefold()
    balance = balance_get(ctx.guild.id, ctx.author.id)
    if word in ("все", "всё"):
        if balance < CASINO_MIN_BET:
            await ctx.reply(
                f"🐵 Недостаточно обезьянок: на счету **{format_monkeys(balance)}**, минимальная ставка — **{format_monkeys(CASINO_MIN_BET)}**.",
                allowed_mentions=discord.AllowedMentions.none(),
            )
            return
        bet = min(balance, CASINO_MAX_BET)
    else:
        bet = _to_int(cleaned)
        if bet is None or bet <= 0:
            await ctx.reply(
                f"🎰 Напиши ставку: `!каз 50` или `!каз всё` (от {CASINO_MIN_BET} до {CASINO_MAX_BET} обезьянок🐵)",
                allowed_mentions=discord.AllowedMentions.none(),
            )
            return
        if bet < CASINO_MIN_BET:
            await ctx.reply(
                f"🎰 Минимальная ставка — **{format_monkeys(CASINO_MIN_BET)}**🐵",
                allowed_mentions=discord.AllowedMentions.none(),
            )
            return
        if bet > CASINO_MAX_BET:
            await ctx.reply(
                f"🎰 Максимальная ставка — **{format_monkeys(CASINO_MAX_BET)}**🐵",
                allowed_mentions=discord.AllowedMentions.none(),
            )
            return
        if balance < bet:
            await ctx.reply(
                f"🐵 Недостаточно обезьянок: на счету **{format_monkeys(balance)}**, а ставка — **{format_monkeys(bet)}**.",
                allowed_mentions=discord.AllowedMentions.none(),
            )
            return
    if random.random() < CASINO_POLICE_CHANCE:
        new_balance = balance_add(ctx.guild.id, ctx.author.id, -CASINO_POLICE_FINE, allow_negative=True)
        embed = discord.Embed(
            title="🚔 Полиция! Нелегальное казино",
            description=(
                "На месте казино оказались полицейские! 👮 Они заметили, что ты играешь в нелегальное казино.\n"
                f"💸 Штраф: **{format_monkeys(CASINO_POLICE_FINE)}**\n"
                f"🐵 Твой баланс: **{format_monkeys(new_balance)}**"
            ),
            color=discord.Color.dark_blue(),
        )
        attach_image(embed, "police")
        await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())
        return
    win = random.random() < CASINO_WIN_CHANCE
    new_balance = balance_add(ctx.guild.id, ctx.author.id, bet if win else -bet)
    if win:
        embed = discord.Embed(
            title="🎉 Победа в казино!",
            description=(
                f"🎰 Ставка: **{format_monkeys(bet)}**\n"
                f"💰 Выигрыш: **+{format_monkeys(bet)}** (x2)\n"
                f"🐵 Баланс: **{format_monkeys(new_balance)}**"
            ),
            color=discord.Color.gold(),
        )
    else:
        embed = discord.Embed(
            title="💀 Проигрыш в казино",
            description=(
                f"🎰 Ставка: **{format_monkeys(bet)}**\n"
                f"😢 Ставка сгорела\n"
                f"🐵 Баланс: **{format_monkeys(new_balance)}**"
            ),
            color=discord.Color.red(),
        )
    attach_image(embed, "kazino")
    await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="казино", description="Казино: удвоить ставку или проиграть")
@app_commands.describe(bet="Ставка от 10 до 100000 обезьянок или «всё»")
async def kazino(ctx: commands.Context, *, bet: str = "") -> None:
    await say_casino(ctx, bet)


@bot.hybrid_command(name="каз", description="Казино: удвоить ставку или проиграть")
@app_commands.describe(bet="Ставка от 10 до 100000 обезьянок или «всё»")
async def kaz(ctx: commands.Context, *, bet: str = "") -> None:
    await say_casino(ctx, bet)


@bot.hybrid_command(name="деп", description="Казино: удвоить ставку или проиграть")
@app_commands.describe(bet="Ставка от 10 до 100000 обезьянок или «всё»")
async def dep(ctx: commands.Context, *, bet: str = "") -> None:
    await say_casino(ctx, bet)


WORK_MIN = 100
WORK_MAX = 500
WORK_QUOTA_MAX = 30
WORK_BONUS_MIN = 1000
WORK_BONUS_MAX = 5000

WORK_MESSAGES: tuple[str, ...] = (
    "🍕 Доставил {n} пицц и получил {m}!",
    "🍔 Слепил {n} бургеров на кухне и получил {m}!",
    "🍳 Приготовил {n} блюд в ресторане и получил {m}!",
    "📦 Перенёс {n} коробок на складе и получил {m}!",
    "🚕 Подвёз {n} пассажиров в такси и получил {m}!",
    "🍜 Сварил {n} порций лапши и получил {m}!",
    "🚚 Разгрузил {n} фур на складе и получил {m}!",
    "🍣 Накатал {n} роллов за смену и получил {m}!",
    "🧹 Помыл {n} тарелок после смены и получил {m}!",
    "🚗 Отвёз {n} пассажиров по городу и получил {m}!",
)


async def say_work(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    earned = random.randint(WORK_MIN, WORK_MAX)
    line = random.choice(WORK_MESSAGES).format(n=random.randint(1, 25), m=format_monkeys(earned))
    quota = progress_get(ctx.guild.id, ctx.author.id).get("work_quota", 0) + 1
    if quota >= WORK_QUOTA_MAX:
        bonus = random.randint(WORK_BONUS_MIN, WORK_BONUS_MAX)
        total = balance_add(ctx.guild.id, ctx.author.id, earned + bonus)
        progress_set(ctx.guild.id, ctx.author.id, "work_quota", 0)
        text = (
            f"{line}\n"
            f"🎉 Премия за 30 смен! Тебе начислено ещё **{format_monkeys(bonus)}**\n"
            f"🐵 Баланс: **{format_monkeys(total)}**\n"
            f"📈 До премии (0)/{WORK_QUOTA_MAX}"
        )
    else:
        total = balance_add(ctx.guild.id, ctx.author.id, earned)
        progress_set(ctx.guild.id, ctx.author.id, "work_quota", quota)
        text = (
            f"{line}\n"
            f"🐵 Баланс: **{format_monkeys(total)}**\n"
            f"📈 До премии ({quota})/{WORK_QUOTA_MAX}"
        )
    await ctx.reply(text, embed=image_embed("rabota"), allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="работа", description="Заработать от 100 до 500 обезьянок")
async def rabota(ctx: commands.Context) -> None:
    await say_work(ctx)


@bot.hybrid_command(name="работать", description="Заработать от 100 до 500 обезьянок")
async def rabotat(ctx: commands.Context) -> None:
    await say_work(ctx)


POOP_MAX_GRAMS = 10000

POOP_MESSAGES: tuple[str, ...] = (
    "💩 Срач века: ты выдал {mass} чистейшего удобрения! 🌱",
    "💩 Ты присел на минутку и оставил {mass} — даже сантехник в шоке! 🚽",
    "💩 Мощный залп: {mass} коричневого счастья! 💥",
    "💩 Копил-копил и накопил {mass} — гордость взяла! 🏆",
    "💩 Твой кишечник устроил салют на {mass}! 🎆",
    "💩 Ты навалил {mass} — соседи снизу в курсе! 🔊",
    "💩 Покакал на {mass} — теперь ты легче и красивее! ✨",
    "💩 Бомба сброшена: {mass} — туалет выжил, но не уверен! 🚽",
    "💩 Ты выдал {mass} — пора открывать завод по удобрениям! 🏭",
    "💩 Такая кучка на {mass}, что мухи прилетели на экскурсию! 🪰",
    "💩 Ты сходил по-крупному: {mass} — смыв не справился! 🌊",
    "💩 Очередной шедевр: {mass} — можно в музей отправлять! 🖼️",
)


def format_mass(grams: int) -> str:
    grams = max(0, int(grams))
    kg, rem = divmod(grams, 1000)
    if kg and rem:
        return f"{kg} кг {rem} г"
    if kg:
        return f"{kg} кг"
    return f"{rem} г"


async def say_poop(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    grams = random.randint(1, POOP_MAX_GRAMS)
    total = progress_add(ctx.guild.id, ctx.author.id, "poop", grams)
    text = (
        f"{random.choice(POOP_MESSAGES).format(mass=format_mass(grams))}\n"
        f"💩 Всего накакано: **{format_mass(total)}**"
    )
    await ctx.reply(text, embed=image_embed("kaka"), allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="какать", description="Покакать и добавить в прогресс")
async def kakat(ctx: commands.Context) -> None:
    await say_poop(ctx)


@bot.hybrid_command(name="покакать", description="Покакать и добавить в прогресс")
async def pokakat(ctx: commands.Context) -> None:
    await say_poop(ctx)


@bot.hybrid_command(name="срать", description="Покакать и добавить в прогресс")
async def srat(ctx: commands.Context) -> None:
    await say_poop(ctx)


@bot.hybrid_command(name="посрать", description="Покакать и добавить в прогресс")
async def posrat(ctx: commands.Context) -> None:
    await say_poop(ctx)


def build_pooptop_embed(guild: discord.Guild | None, rows: list[tuple[int, int]]) -> discord.Embed:
    embed = discord.Embed(
        title="💩 Топ-5 — какашки",
        color=discord.Color.from_rgb(139, 90, 43),
    )
    medals = ("🥇", "🥈", "🥉", "4️⃣", "5️⃣")
    lines: list[str] = []
    for index, (user_id, grams) in enumerate(rows[:5]):
        member = guild.get_member(user_id) if guild is not None else None
        if member is not None:
            name = getattr(member, "display_name", None) or member.name
        else:
            name = f"участник {user_id}"
        safe_name = discord.utils.escape_markdown(name)[:32]
        lines.append(f"{medals[index]} **{safe_name}** — {format_mass(grams)}")
    embed.description = "\n".join(lines)
    embed.set_footer(text=f"Всего какавших: {len(poop_top(guild.id, 100000)) if guild else 0}")
    attach_image(embed, "topkaka")
    return embed


async def say_poop_top(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    rows = poop_top(ctx.guild.id, 5)
    embed = build_pooptop_embed(ctx.guild, rows)
    if not rows:
        embed.description = "Пока никто не какал — начни с `!какать`!"
    await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="топкакунов", description="Топ-5 по какашкам")
async def topkakunov(ctx: commands.Context) -> None:
    await say_poop_top(ctx)


@bot.hybrid_command(name="топкакашек", description="Топ-5 по какашкам")
async def topkakashek(ctx: commands.Context) -> None:
    await say_poop_top(ctx)


@bot.hybrid_command(name="топкакашки", description="Топ-5 по какашкам")
async def topkakashki(ctx: commands.Context) -> None:
    await say_poop_top(ctx)


@bot.hybrid_command(name="топсрунов", description="Топ-5 по какашкам")
async def topsrunov(ctx: commands.Context) -> None:
    await say_poop_top(ctx)


@bot.hybrid_command(name="какашкитоп", description="Топ-5 по какашкам")
async def kakashkitop(ctx: commands.Context) -> None:
    await say_poop_top(ctx)


@bot.hybrid_command(name="срунытоп", description="Топ-5 по какашкам")
async def srunytop(ctx: commands.Context) -> None:
    await say_poop_top(ctx)


SIX_SEVEN_PHRASES: tuple[str, ...] = (
    "💀 Сдохни, выблядок, несмешной мем, иди нахуй!",
    "🤡 Иди нахуй, уёбок, твой мем — кринж помойный!",
    "🖕 Завали ебало, хуесос, твой мем даже боту противен!",
    "🤬 Ты такой тупой пиздюк, что даже мем из тебя не вышел!",
    "💩 Мем — говно, а ты — его главный автор, съеби нахуй!",
    "🚮 Выблядок тупой, твой мем — мусор, иди нахуй!",
    "🧠 Долбоёб безмозглый, мозг к мему не прилагается, иди нахуй!",
    "🔥 Чмо ебаное, твой мем — хуйня, проваливай нахуй!",
    "👎 Несмешная хуета, уёбок, тебя даже в помойке засмеют!",
    "🤮 Уёбище ебаное, ты зачем эту хуйню тут написал?!",
    "💀 Заткнись, хуйло, от твоего мема одни срамы!",
    "🖕 Хуесос вонючий, иди нахуй со своим мемом!",
    "🤡 Пиздюк тупой, твой мем — позор, проваливай нахуй!",
    "💩 Ебаный выродок, твой мем — хуйня, иди нахуй!",
    "👏 Молодец, уёбок, таким дебилом и оставайся!",
    "🤢 Дебил, твой мем — кринж, свали нахуй отсюда!",
    "🖕 Иди ты нахуй, гений, твой мем — хуета!",
    "🤡 Лол, это че за хуйня, уёбок? Никто не смеётся!",
    "💀 Сдохни от кринжа, придурок, твой мем — помойка!",
    "🤬 Заткнись уже, долбоёб, от твоего мема тошнит!",
    "💩 Насрал ты мемом, а не мем сделал, уёбок!",
    "🔥 Гори в аду со своим мемом, хуйло ебаное!",
    "🧠 Мозгов ноль, зато гонору, пиздюк тупой!",
    "👎 Твой мем — мусор, а ты — его создатель, уёбок!",
    "🤮 Фу, хуета какая, кто этого дебила вообще пустил?",
    "🖕 Тебя мама не учила мемы делать, долбоёб?",
    "💀 Ты вообще видел, что ты прислал, дебил ебаный?",
    "🤡 Клоун ебаный, твой мем — цирк, иди нахуй!",
    "🚮 Мусорка плачет по твоему мему, хуйло!",
    "🤬 Хуйня полная, уёбок, перестань позориться!",
    "💩 Говно на палочке, а не мем, дебил!",
    "👏 Браво, гений хуев, ты побил рекорд тупости!",
    "🖕 Слейся нахуй, мемчик у тебя как из жопы!",
    "🔥 Ебаный пиздюк, твой мем — пожар в навозной куче!",
    "🤢 Тошнит от такого мема, сгинь нахуй, уёбок!",
    "💀 Ты тупой, как пробка, и мемы у тебя такие же!",
    "🤡 Позорище, слышишь, уёбок? Твой мем — днище!",
    "👎 Не смешно, хуйло, иди нахуй со своим высером!",
    "🚮 Выкинь свой мем в мусорку и не позорься, уёбок!",
    "🤬 Сдохни, хуйло, твой мем даже собаки не едят!",
    "💩 Ты и твой мем — единое целое: оба говно!",
    "🧠 Мозг не установлен, зато мем есть, дебил?",
    "🖕 Иди нахуй, ты меня утомил, уёбок!",
    "🔥 Хуета, ебаный пиздюк, выключи интернет!",
    "🤡 Ты смешной только тем, что тупой, уёбок!",
)
SIX_SEVEN_LOVE_CHANCE = 0.03


async def say_67(ctx: commands.Context) -> None:
    if random.random() < SIX_SEVEN_LOVE_CHANCE:
        await ctx.reply("67!", embed=image_embed("67"), allowed_mentions=discord.AllowedMentions.none())
        return
    await ctx.reply(random.choice(SIX_SEVEN_PHRASES), embed=image_embed("67"), allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="67", description="Грубый мем 67 (осторожно, очень грубо)")
async def six_seven(ctx: commands.Context) -> None:
    await say_67(ctx)


STEAL_SUCCESS_CHANCE = 0.3
STEAL_MIN_PERCENT = 5
STEAL_MAX_PERCENT = 20


async def say_steal(ctx: commands.Context, target_raw: str = "") -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    query = normalize_member_query(target_raw)
    if not query:
        await ctx.reply(
            "🥷 Напиши, у кого украсть: `!кража @ник` или `!кража Ник`",
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    target = resolve_member_by_query(ctx.guild, target_raw)
    if target is None:
        await ctx.reply(
            f"🥷 Не нашёл участника «{query[:100]}» на сервере.",
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    if target.id == ctx.author.id:
        await ctx.reply("🥷 Нельзя украсть обезьянок у самого себя! 🙃")
        return
    if target.bot:
        await ctx.reply("🥷 У ботов обезьянок нет — красть нечего! 🤖")
        return
    thief_name = discord.utils.escape_markdown(getattr(ctx.author, "display_name", None) or ctx.author.name)
    victim_name = discord.utils.escape_markdown(getattr(target, "display_name", None) or target.name)
    victim_balance = balance_get(ctx.guild.id, target.id)
    if victim_balance <= 0:
        embed = discord.Embed(
            title="🥷 Кража не удалась",
            description=f"**{thief_name}** попытался украсть обезьянок у **{victim_name}**, но у жертвы пусто! 🕳️✨",
            color=discord.Color.dark_gray(),
        )
        attach_image(embed, "krazha")
        await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())
        return
    if random.random() < STEAL_SUCCESS_CHANCE:
        percent = random.randint(STEAL_MIN_PERCENT, STEAL_MAX_PERCENT)
        amount = min(victim_balance, max(1, round(victim_balance * percent / 100)))
        balance_add(ctx.guild.id, target.id, -amount)
        new_thief_balance = balance_add(ctx.guild.id, ctx.author.id, amount)
        embed = discord.Embed(
            title="🥷 Кража удалась!",
            description=(
                f"**{thief_name}** украл **{format_monkeys(amount)}** у **{victim_name}**! 💸\n"
                f"📊 Это {percent}% от кошелька жертвы\n"
                f"🐵 Твой баланс: **{format_monkeys(new_thief_balance)}**"
            ),
            color=discord.Color.gold(),
        )
    else:
        embed = discord.Embed(
            title="🚨 Кража провалилась!",
            description=(
                f"**{thief_name}** попытался украсть обезьянок у **{victim_name}**, но его поймали! 😂\n"
                f"🐵 Баланс без изменений: **{format_monkeys(balance_get(ctx.guild.id, ctx.author.id))}**"
            ),
            color=discord.Color.red(),
        )
    attach_image(embed, "krazha")
    await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="кража", description="Украсть от 5% до 20% обезьянок у участника")
@app_commands.describe(target="Ник или @упоминание участника")
async def krazha(ctx: commands.Context, *, target: str = "") -> None:
    await say_steal(ctx, target)


@bot.hybrid_command(name="украсть", description="Украсть от 5% до 20% обезьянок у участника")
@app_commands.describe(target="Ник или @упоминание участника")
async def ukrast(ctx: commands.Context, *, target: str = "") -> None:
    await say_steal(ctx, target)


TRANSFER_FEE_PERCENT = 10
TRANSFER_MIN = 2


def parse_transfer_amount(raw: str, balance: int) -> tuple[int | None, str]:
    cleaned = str(raw).strip().replace(" ", "").replace("_", "").replace("ё", "е")
    word = cleaned.casefold()
    if word in ("все", "всё"):
        if balance < TRANSFER_MIN:
            return None, (
                f"🐵 Недостаточно обезьянок для перевода: на счету **{format_monkeys(balance)}**,"
                f" минимум — **{format_monkeys(TRANSFER_MIN)}**."
            )
        return balance, ""
    amount = _to_int(cleaned)
    if amount is None or amount <= 0:
        return None, "💸 Напиши сумму числом или `всё`: `!перевести @ник 100` или `!перевести Ник всё`"
    if amount < TRANSFER_MIN:
        return None, f"💸 Минимальная сумма перевода — **{format_monkeys(TRANSFER_MIN)}**🐵"
    if balance < amount:
        return None, (
            f"🐵 Недостаточно обезьянок: на счету **{format_monkeys(balance)}**,"
            f" а перевод — **{format_monkeys(amount)}**."
        )
    return amount, ""


async def say_transfer(ctx: commands.Context, target_raw: str = "", amount_raw: str = "") -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    query = normalize_member_query(target_raw)
    if not query or not str(amount_raw).strip():
        await ctx.reply(
            "💸 Напиши, кому и сколько перевести: `!перевести @ник 100` или `!перевести Ник всё`",
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    target = resolve_member_by_query(ctx.guild, target_raw)
    if target is None:
        await ctx.reply(
            f"💸 Не нашёл участника «{query[:100]}» на сервере.",
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    if target.id == ctx.author.id:
        await ctx.reply("💸 Нельзя перевести обезьянок самому себе! 🙃")
        return
    if target.bot:
        await ctx.reply("💸 Ботам переводить нельзя — у них и так всё есть! 🤖")
        return
    balance = balance_get(ctx.guild.id, ctx.author.id)
    amount, error_text = parse_transfer_amount(amount_raw, balance)
    if amount is None:
        await ctx.reply(error_text, allowed_mentions=discord.AllowedMentions.none())
        return
    received = amount * (100 - TRANSFER_FEE_PERCENT) // 100
    if received < 1:
        received = 1
    if received > amount:
        received = amount
    fee = amount - received
    sender_name = discord.utils.escape_markdown(getattr(ctx.author, "display_name", None) or ctx.author.name)
    recipient_name = discord.utils.escape_markdown(getattr(target, "display_name", None) or target.name)
    new_sender_balance = balance_add(ctx.guild.id, ctx.author.id, -amount)
    new_recipient_balance = balance_add(ctx.guild.id, target.id, received)
    embed = discord.Embed(
        title="💸 Перевод выполнен!",
        description=(
            f"**{sender_name}** ➡️ **{recipient_name}**\n"
            f"💰 Сумма перевода: **{format_monkeys(amount)}**\n"
            f"🏦 Комиссия {TRANSFER_FEE_PERCENT}%: **{format_monkeys(fee)}**\n"
            f"📬 Получателю дойдёт: **{format_monkeys(received)}**\n"
            f"🐵 Твой баланс: **{format_monkeys(new_sender_balance)}**\n"
            f"💰 Баланс получателя: **{format_monkeys(new_recipient_balance)}**"
        ),
        color=discord.Color.green(),
    )
    attach_image(embed, "perevod")
    await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="перевести", description="Перевести обезьянок участнику (комиссия 10%)")
@app_commands.describe(target="Ник или @упоминание получателя", amount="Сколько обезьянок или «всё»")
async def perevesti(ctx: commands.Context, target: str = "", amount: str = "") -> None:
    await say_transfer(ctx, target, amount)


@bot.hybrid_command(name="перевод", description="Перевести обезьянок участнику (комиссия 10%)")
@app_commands.describe(target="Ник или @упоминание получателя", amount="Сколько обезьянок или «всё»")
async def perevod(ctx: commands.Context, target: str = "", amount: str = "") -> None:
    await say_transfer(ctx, target, amount)


@bot.hybrid_command(name="сбп", description="Перевести обезьянок участнику (комиссия 10%)")
@app_commands.describe(target="Ник или @упоминание получателя", amount="Сколько обезьянок или «всё»")
async def sbp(ctx: commands.Context, target: str = "", amount: str = "") -> None:
    await say_transfer(ctx, target, amount)


@bot.hybrid_command(name="перекинуть", description="Перевести обезьянок участнику (комиссия 10%)")
@app_commands.describe(target="Ник или @упоминание получателя", amount="Сколько обезьянок или «всё»")
async def perekinut(ctx: commands.Context, target: str = "", amount: str = "") -> None:
    await say_transfer(ctx, target, amount)


BANK_DEPOSIT_WORDS = ("пополнить", "положить", "внести", "закинуть")
BANK_WITHDRAW_WORDS = ("снять", "вывести", "обналичить")


async def say_bank(ctx: commands.Context, action_raw: str = "", amount_raw: str = "") -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    action = str(action_raw).strip().casefold()
    cash = balance_get(ctx.guild.id, ctx.author.id)
    bank = int(progress_get(ctx.guild.id, ctx.author.id).get("bank", 0) or 0)
    if not action:
        await ctx.reply(
            f"🏦 В банке: **{format_monkeys(bank)}**\n"
            f"🐵 Наличные: **{format_monkeys(cash)}**\n"
            "💡 `!банк пополнить 100` · `!банк снять всё`",
            embed=image_embed("bank"),
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    deposit = action in BANK_DEPOSIT_WORDS
    withdraw = action in BANK_WITHDRAW_WORDS
    if not deposit and not withdraw:
        await ctx.reply(
            "🏦 Что сделать с банком? `!банк пополнить 100` или `!банк снять всё`",
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    cleaned = str(amount_raw).strip().replace(" ", "").replace("_", "").replace("ё", "е")
    word = cleaned.casefold()
    source = cash if deposit else bank
    if word in ("все", "всё"):
        if source <= 0:
            text = "🐵 Наличных нет — нечего класть в банк." if deposit else "🏦 В банке пусто — нечего снимать."
            await ctx.reply(text, allowed_mentions=discord.AllowedMentions.none())
            return
        amount = source
    else:
        amount = _to_int(cleaned)
        if amount is None or amount <= 0:
            hint = "!банк пополнить 100" if deposit else "!банк снять 100"
            await ctx.reply(
                f"🏦 Напиши сумму числом или `всё`: `{hint}`",
                allowed_mentions=discord.AllowedMentions.none(),
            )
            return
        if amount > source:
            if deposit:
                text = (
                    f"🐵 Недостаточно наличных: на руках **{format_monkeys(cash)}**,"
                    f" а положить хочешь **{format_monkeys(amount)}**."
                )
            else:
                text = (
                    f"🏦 В банке меньше: на счёте **{format_monkeys(bank)}**,"
                    f" а снять хочешь **{format_monkeys(amount)}**."
                )
            await ctx.reply(text, allowed_mentions=discord.AllowedMentions.none())
            return
    if deposit:
        new_cash = balance_add(ctx.guild.id, ctx.author.id, -amount)
        new_bank = progress_add(ctx.guild.id, ctx.author.id, "bank", amount)
        embed = discord.Embed(
            title="🏦 Пополнение банка",
            description=(
                f"💳 Положил в банк: **{format_monkeys(amount)}**\n"
                f"🏦 В банке: **{format_monkeys(new_bank)}**\n"
                f"🐵 Наличные: **{format_monkeys(new_cash)}**"
            ),
            color=discord.Color.green(),
        )
    else:
        new_bank = progress_add(ctx.guild.id, ctx.author.id, "bank", -amount)
        new_cash = balance_add(ctx.guild.id, ctx.author.id, amount)
        embed = discord.Embed(
            title="🏦 Снятие со счёта",
            description=(
                f"💵 Снял из банка: **{format_monkeys(amount)}**\n"
                f"🐵 Наличные: **{format_monkeys(new_cash)}**\n"
                f"🏦 В банке: **{format_monkeys(new_bank)}**"
            ),
            color=discord.Color.blurple(),
        )
    attach_image(embed, "bank")
    await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="банк", description="Банк: пополнить или снять электронных обезьянок")
@app_commands.describe(action="пополнить или снять", amount="Сумма или «всё»")
async def bank(ctx: commands.Context, action: str = "", amount: str = "") -> None:
    await say_bank(ctx, action, amount)


PORNO_URL = "https://rt.pornhub.org/"


@bot.hybrid_command(name="порно", description="Ссылка для взрослых 🔞")
async def porno(ctx: commands.Context) -> None:
    await ctx.reply(PORNO_URL, embed=image_embed("porno"), allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="порнуха", description="Ссылка для взрослых 🔞")
async def pornuha(ctx: commands.Context) -> None:
    await porno.callback(ctx)


JERK_MAX_ML = 1001
JERK_MESSAGES: tuple[str, ...] = (
    "💦 Кончил слабо",
    "🤤 Обкончался",
    "💦 Камшотик",
    "🔥 Мега шот",
    "🫙 Сухой выстрел",
    "😪 Ни капли",
    "⛲ Фонтан до потолка",
    "🎯 Снайперский залп",
    "💧 Капля в море",
    "💥 Мощный выстрел",
    "🌊 Струя на полкомнаты",
    "😂 Слабовато, братан",
    "🚰 Кран сорвало",
    "🏞️ Водопад, блин",
    "😑 Опять сухарь",
    "🎇 Плотный заряд",
    "🧻 Держи салфетку",
    "💦 Неплохой настрел",
    "🌊 Ты всю комнату залил",
    "🍾 Полторашка!",
)


def format_volume(ml: int) -> str:
    ml = max(0, int(ml))
    liters, rem = divmod(ml, 1000)
    if liters and rem:
        return f"{liters} л {rem} мл"
    if liters:
        return f"{liters} л"
    return f"{rem} мл"


async def say_jerk(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    ml = random.randint(0, JERK_MAX_ML)
    total = progress_add(ctx.guild.id, ctx.author.id, "jerk", ml)
    text = (
        f"{random.choice(JERK_MESSAGES)} — **{format_volume(ml)}**\n"
        f"💦 Всего накончено: **{format_volume(total)}**"
    )
    await ctx.reply(text, embed=image_embed("drochka"), allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="дрочить", description="Подрочить и добавить в прогресс")
async def drochit(ctx: commands.Context) -> None:
    await say_jerk(ctx)


@bot.hybrid_command(name="дрочка", description="Подрочить и добавить в прогресс")
async def drochka(ctx: commands.Context) -> None:
    await say_jerk(ctx)


def jerk_top(guild_id: int, limit: int = 5) -> list[tuple[int, int]]:
    users = PROGRESS.get(str(guild_id), {})
    rows: list[tuple[int, int]] = []
    for uid_raw, entry in users.items():
        if not isinstance(entry, dict):
            continue
        uid = _to_int(uid_raw)
        ml = _to_int(entry.get("jerk")) or 0
        if uid is not None and ml > 0:
            rows.append((uid, ml))
    rows.sort(key=lambda item: (-item[1], item[0]))
    return rows[:limit]


def build_jerktop_embed(guild: discord.Guild | None, rows: list[tuple[int, int]]) -> discord.Embed:
    embed = discord.Embed(
        title="💦 Топ-5 — дрочуны",
        color=discord.Color.from_rgb(0, 170, 255),
    )
    medals = ("🥇", "🥈", "🥉", "4️⃣", "5️⃣")
    lines: list[str] = []
    for index, (user_id, ml) in enumerate(rows[:5]):
        member = guild.get_member(user_id) if guild is not None else None
        if member is not None:
            name = getattr(member, "display_name", None) or member.name
        else:
            name = f"участник {user_id}"
        safe_name = discord.utils.escape_markdown(name)[:32]
        lines.append(f"{medals[index]} **{safe_name}** — {format_volume(ml)}")
    embed.description = "\n".join(lines)
    embed.set_footer(text=f"Всего дрочунов: {len(jerk_top(guild.id, 100000)) if guild else 0}")
    attach_image(embed, "topdrochka")
    return embed


async def say_jerk_top(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    rows = jerk_top(ctx.guild.id, 5)
    embed = build_jerktop_embed(ctx.guild, rows)
    if not rows:
        embed.description = "Пока никто не дрочил — начни с `!дрочка`!"
    await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="топдрочунов", description="Топ-5 по дрочке")
async def topdrochunov(ctx: commands.Context) -> None:
    await say_jerk_top(ctx)


@bot.hybrid_command(name="дрочкатопы", description="Топ-5 по дрочке")
async def drochkatopy(ctx: commands.Context) -> None:
    await say_jerk_top(ctx)


@bot.hybrid_command(name="топдрочил", description="Топ-5 по дрочке")
async def topdrochil(ctx: commands.Context) -> None:
    await say_jerk_top(ctx)


PEE_MAX_ML = 3000
PEE_COLOR = discord.Color.from_rgb(255, 214, 0)
PEE_MESSAGES: tuple[str, ...] = (
    "💛 Жёлтая струя",
    "🟡 Ссыкляк",
    "💧 Капнул в штаны",
    "🚽 Мимо унитаза",
    "🌊 Потоп в туалете",
    "🟡 Цвет — как янтарь",
    "💦 Тонкой струйкой",
    "😳 Обоссался со страху",
    "🤣 Соседи снизу в восторге",
    "🫗 Полный бачок",
    "💛 Мощный напор",
    "🟡 Моча-компот",
    "🚽 Попал точно в цель",
    "💧 Три капли",
    "🌊 Залил весь пол",
    "😅 Терпел-терпел — и как дал",
    "🟡 Янтарный водопад",
    "🫙 Сухо, даже не капнуло",
    "💦 Фонтан из штанов",
    "🚽 Унитаз в шоке",
)


async def say_pee(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    ml = random.randint(0, PEE_MAX_ML)
    total = progress_add(ctx.guild.id, ctx.author.id, "pee", ml)
    phrase = random.choice(PEE_MESSAGES)
    embed = discord.Embed(
        title="💛 Поссал!",
        description=(
            f"{phrase} — **{format_volume(ml)}**\n"
            f"💧 Всего нассано: **{format_volume(total)}**"
        ),
        color=PEE_COLOR,
    )
    attach_image(embed, "pee")
    await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="поссать", description="Поссать и добавить в прогресс")
async def possat(ctx: commands.Context) -> None:
    await say_pee(ctx)


@bot.hybrid_command(name="посать", description="Поссать и добавить в прогресс")
async def posat(ctx: commands.Context) -> None:
    await say_pee(ctx)


@bot.hybrid_command(name="пописать", description="Поссать и добавить в прогресс")
async def popisat(ctx: commands.Context) -> None:
    await say_pee(ctx)


@bot.hybrid_command(name="писать", description="Поссать и добавить в прогресс")
async def pisat(ctx: commands.Context) -> None:
    await say_pee(ctx)


@bot.hybrid_command(name="ссать", description="Поссать и добавить в прогресс")
async def ssat(ctx: commands.Context) -> None:
    await say_pee(ctx)


@bot.hybrid_command(name="мочиться", description="Поссать и добавить в прогресс")
async def mochitsya(ctx: commands.Context) -> None:
    await say_pee(ctx)


@bot.hybrid_command(name="помочиться", description="Поссать и добавить в прогресс")
async def pomochitsya(ctx: commands.Context) -> None:
    await say_pee(ctx)


def pee_top(guild_id: int, limit: int = 5) -> list[tuple[int, int]]:
    users = PROGRESS.get(str(guild_id), {})
    rows: list[tuple[int, int]] = []
    for uid_raw, entry in users.items():
        if not isinstance(entry, dict):
            continue
        uid = _to_int(uid_raw)
        ml = _to_int(entry.get("pee")) or 0
        if uid is not None and ml > 0:
            rows.append((uid, ml))
    rows.sort(key=lambda item: (-item[1], item[0]))
    return rows[:limit]


def build_peetop_embed(guild: discord.Guild | None, rows: list[tuple[int, int]]) -> discord.Embed:
    embed = discord.Embed(
        title="💛 Топ-5 — ссыкуны",
        color=PEE_COLOR,
    )
    medals = ("🥇", "🥈", "🥉", "4️⃣", "5️⃣")
    lines: list[str] = []
    for index, (user_id, ml) in enumerate(rows[:5]):
        member = guild.get_member(user_id) if guild is not None else None
        if member is not None:
            name = getattr(member, "display_name", None) or member.name
        else:
            name = f"участник {user_id}"
        safe_name = discord.utils.escape_markdown(name)[:32]
        lines.append(f"{medals[index]} **{safe_name}** — {format_volume(ml)}")
    embed.description = "\n".join(lines)
    embed.set_footer(text=f"Всего поссавших: {len(pee_top(guild.id, 100000)) if guild else 0}")
    attach_image(embed, "toppee")
    return embed


async def say_pee_top(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    rows = pee_top(ctx.guild.id, 5)
    embed = build_peetop_embed(ctx.guild, rows)
    if not rows:
        embed.description = "Пока никто не писал — начни с `!поссать`!"
    await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="топсыкунов", description="Топ-5 по ссанью")
async def topsykunov(ctx: commands.Context) -> None:
    await say_pee_top(ctx)


@bot.hybrid_command(name="топссыкунов", description="Топ-5 по ссанью")
async def topssykunov(ctx: commands.Context) -> None:
    await say_pee_top(ctx)


@bot.hybrid_command(name="топобоссышей", description="Топ-5 по ссанью")
async def topobossyshey(ctx: commands.Context) -> None:
    await say_pee_top(ctx)


@bot.hybrid_command(name="топссанья", description="Топ-5 по ссанью")
async def topssanya(ctx: commands.Context) -> None:
    await say_pee_top(ctx)


@bot.hybrid_command(name="топмочи", description="Топ-5 по ссанью")
async def topmochi(ctx: commands.Context) -> None:
    await say_pee_top(ctx)


ROBBERY_SUCCESS_CHANCE = 0.25
ROBBERY_FAIL_CHANCE = 0.6
ROBBERY_FINE_CHANCE = 0.15
ROBBERY_SUCCESS_MIN = 2500
ROBBERY_SUCCESS_MAX = 10000
ROBBERY_FINE_MIN = 500
ROBBERY_FINE_MAX = 1500

ROBBERY_SUCCESS_PHRASES: tuple[str, ...] = (
    "🦹 Ты вскрыл сейф банка и вынес всё, что плохо лежало!",
    "💰 Ограбление века: сигнализация молчала, а ты уже далеко с добычей!",
    "🏦 Ты прошёл в хранилище через вентиляцию — и не зря!",
    "🚗 План сработал идеально: подкоп, сейф и быстрый побег!",
    "🎭 Маска, перчатки, наглость — и банк остался без части обезьянок!",
)
ROBBERY_FAIL_PHRASES: tuple[str, ...] = (
    "🚨 Сигнализация завыла, и ты еле унёс ноги пустым.",
    "👮 Охрана заметила тебя ещё на входе — пришлось ретироваться.",
    "🚪 Дверь сейфа оказалась крепче, чем твои планы.",
    "🐕 Сторожевой пёс проснулся и спугнул тебя.",
    "📹 Камеры всё записали, а добыча ускользнула.",
)
ROBBERY_FINE_PHRASES: tuple[str, ...] = (
    "🚔 Полиция уже ждала у выхода — пришлось заплатить.",
    "👮 Тебя поймали с поличным и выписали штраф.",
    "💰 Охрана вернула деньги и добавила штраф сверху.",
    "⚖️ Судья строг: штраф за попытку ограбления.",
    "🚨 Сработала тревога, и штраф прилетел быстрее полиции.",
)
ROBBERY_COLOR = discord.Color.from_rgb(255, 196, 0)


async def say_robbery(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    roll = random.random()
    guild_id = ctx.guild.id
    user_id = ctx.author.id
    if roll < ROBBERY_SUCCESS_CHANCE:
        amount = random.randint(ROBBERY_SUCCESS_MIN, ROBBERY_SUCCESS_MAX)
        new_balance = balance_add(guild_id, user_id, amount)
        phrase = random.choice(ROBBERY_SUCCESS_PHRASES)
        embed = discord.Embed(
            title="🦹 Ограбление банка удалось!",
            description=(
                f"{phrase}\n"
                f"💰 Добыча: **+{format_monkeys(amount)}**\n"
                f"🐵 Баланс: **{format_monkeys(new_balance)}**"
            ),
            color=ROBBERY_COLOR,
        )
    elif roll < ROBBERY_SUCCESS_CHANCE + ROBBERY_FAIL_CHANCE:
        phrase = random.choice(ROBBERY_FAIL_PHRASES)
        embed = discord.Embed(
            title="🚨 Ограбление провалилось!",
            description=(
                f"{phrase}\n"
                f"🐵 Баланс без изменений: **{format_monkeys(balance_get(guild_id, user_id))}**"
            ),
            color=discord.Color.from_rgb(120, 120, 130),
        )
    else:
        fine = random.randint(ROBBERY_FINE_MIN, ROBBERY_FINE_MAX)
        new_balance = balance_add(guild_id, user_id, -fine, allow_negative=True)
        phrase = random.choice(ROBBERY_FINE_PHRASES)
        embed = discord.Embed(
            title="🚔 Ограбление сорвалось — штраф!",
            description=(
                f"{phrase}\n"
                f"💸 Штраф: **−{format_monkeys(fine)}**\n"
                f"🐵 Баланс: **{format_monkeys(new_balance)}**"
            ),
            color=discord.Color.from_rgb(220, 70, 70),
        )
    attach_image(embed, "ograblenie")
    await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="ограбление", description="Ограбить банк: 2500–10000 обезьянок или штраф")
async def ograblenie_cmd(ctx: commands.Context) -> None:
    await say_robbery(ctx)


@bot.hybrid_command(name="граба", description="Ограбить банк: 2500–10000 обезьянок или штраф")
async def graba_cmd(ctx: commands.Context) -> None:
    await say_robbery(ctx)


IQ_MAX = 300
IQ_PHRASES: tuple[tuple[int, int, tuple[str, ...]], ...] = (
    (0, 30, (
        "мозг не найден, но самооценка на месте.",
        "умнее табуретки, но табуретка хотя бы не хвастается.",
        "обезьянки смотрят на тебя как на старшего.",
        "живое доказательство, что думать необязательно.",
        "в голове только эхо и лёгкая музыка.",
        "банан и тот задумался бы, а ты — нет.",
        "если бы глупость была талантом, ты был бы гением.",
        "мозг подключён, но розетка не работает.",
        "твои мысли стучатся в открытую дверь и всё равно не заходят.",
        "улитка на твоём фоне — интеллектуал.",
    )),
    (31, 60, (
        "почти плинтус, но с амбициями.",
        "думать для тебя — как бегать в мешке: весело, но бессмысленно.",
        "в голове каша, но без крупы.",
        "хомячок передаёт привет и говорит, что ты справляешься не хуже.",
        "букварь пройден, но буквы запомнились не все.",
        "умеешь задумываться, но не умеешь додумывать.",
        "мысли надуваются и улетают.",
        "один носок умнее тебя, потому что хотя бы знает, где его пара.",
        "стая приняла тебя за своего и гордится.",
        "собираешь пазл из двух деталей, но и тут нужна подсказка.",
    )),
    (61, 90, (
        "ниже среднего, но обаянием берёшь.",
        "соображаешь медленно, зато почти всегда не в тему.",
        "оценки в школе были «удовлетворительно», и это максимум.",
        "хватает на то, чтобы заказать пиццу, и на то, чтобы её найти.",
        "половина мозга работает, вторая половина — в отпуске.",
        "ты не глупый, ты просто думаешь вслух и не туда.",
        "смартфон умнее, но он хотя бы заряжается.",
        "мысль приходит вовремя, но обычно не к тебе.",
        "ум на уровне «додумался сесть на стул».",
        "ты попал в точку, но мимо вопроса.",
    )),
    (91, 120, (
        "средний IQ: ни гений, ни бревно.",
        "умеешь думать, но предпочитаешь не напрягаться.",
        "хватает на простые вопросы и сложные бутерброды.",
        "знаешь, что такое логика, но применяешь её только в спорах.",
        "троечник с амбициями.",
        "иногда ты такой умный, что сам себя не понимаешь.",
        "считать сдачу умеешь — уже плюс.",
        "мысли есть, но они под грифом «секретно» даже для тебя.",
        "инструкцию читаешь, когда уже сломал.",
        "иногда попадаешь в цель — обычно в свою ногу.",
    )),
    (121, 150, (
        "нормальный IQ: с тобой можно поговорить и не уснуть.",
        "мозг работает, но иногда буксует.",
        "читал книги, но картинки запомнились лучше.",
        "умеешь поддержать разговор, если он о еде.",
        "планы строишь, но потом забываешь, зачем.",
        "собираешь пазлы без инструкции — иногда даже правильно.",
        "идеи приходят, но обычно после дедлайна.",
        "найдёшь выход, но сначала проверишь все тупики.",
        "умный, но ленивый — классика.",
        "средний ум и золотая середина.",
    )),
    (151, 180, (
        "уважение! Ты умнее половины сервера.",
        "мозг прокачан, но требует перезагрузки.",
        "понимаешь слова «анализ» и «синтез», даже если не различаешь их.",
        "учился, старался, что-то даже осталось.",
        "можешь объяснить сложное простыми словами.",
        "пазл собираешь, даже если детали от другой картинки.",
        "логика есть, но иногда она спит.",
        "попадаешь в цель с первого раза — если повезёт.",
        "идеи есть, и иногда даже дельные.",
        "замечаешь детали, которые остальные пропускают.",
    )),
    (181, 210, (
        "крепкий ум! С тобой можно и в разведку, и в калькулятор.",
        "мозг работает как часы, но иногда сбивается.",
        "ты умнее, чем хочешь казаться.",
        "уровень «почти отличник».",
        "можешь вести дискуссию и не запутаться в двух словах.",
        "собираешь пазлы с закрытыми глазами (почти).",
        "прогресс налицо: ты понимаешь, что ничего не понимаешь.",
        "гениальные мысли приходят чаще, чем уходят.",
        "до гения — как до Луны, но ты уже в ракете.",
        "меткость мысли — 8 из 10.",
    )),
    (211, 240, (
        "умник на подходе! Ещё немного — и станешь занудой.",
        "мозг как спортзал: иногда там даже тренируются.",
        "ты явно выше среднего. Сервер гордится!",
        "читал «Войну и мир»? Даже если нет — звучит солидно.",
        "собираешь пазлы с первого раза и ещё учишь других.",
        "профессор на минималках.",
        "планируешь на шаг вперёд и не всегда спотыкаешься.",
        "идеи сыпятся как из рога изобилия.",
        "топ-1% сервера по версии бота.",
        "точность мысли — 9 из 10.",
    )),
    (241, 270, (
        "ух ты, умник! Такой IQ даже завидно.",
        "мозг работает на турбонаддуве.",
        "видишь дальше остальных — или просто носишь очки.",
        "профессор на полставки.",
        "ты выше 90% населения и не стесняешься.",
        "собираешь пазлы с завязанными глазами.",
        "идеи приходят пачками, как СМС от банка.",
        "твой интеллект — оружие массового поражения.",
        "ты не промахиваешься. Почти.",
        "мозг на орбите, осталось вернуть на Землю.",
    )),
    (271, 300, (
        "гений! Тебе памятник ставить, только сначала подумай зачем.",
        "таких мозгов даже у бота нет.",
        "постиг смысл жизни? Поделись, мы тоже хотим.",
        "Нобелевка по-твоему ждёт. Осталось придумать за что.",
        "ты умнее, чем все вместе взятые твои мысли.",
        "мозг на максималках, осталось только понять, куда летим.",
        "можешь объяснить, зачем нужна ложка для супа.",
        "легенда сервера! IQ как у суперкомпьютера.",
        "поздравляем, ты — исключение из правил!",
        "король IQ. Мозг заслужил корону.",
    )),
)


IQ_WEIGHT_POWER = 2.5  # перекос распределения в сторону маленького IQ


def roll_iq(value: float | None = None) -> int:
    """Случайный IQ 0..300 с перекосом к маленьким значениям (высокий — редкость)."""
    roll = random.random() if value is None else max(0.0, min(0.999999, float(value)))
    return min(IQ_MAX, int(round(IQ_MAX * (roll ** IQ_WEIGHT_POWER))))


def iq_phrase(iq: int) -> str:
    for low, high, phrases in IQ_PHRASES:
        if low <= iq <= high:
            return random.choice(phrases)
    return random.choice(IQ_PHRASES[-1][2])


async def say_iq(ctx: commands.Context) -> None:
    iq = roll_iq()
    phrase = iq_phrase(iq)
    await ctx.reply(
        f"🧠 Ваш IQ - {iq} — {phrase}",
        embed=image_embed("iq"),
        allowed_mentions=discord.AllowedMentions.none(),
    )


@bot.hybrid_command(name="iq", description="Узнать свой IQ от 0 до 300")
async def iq_cmd(ctx: commands.Context) -> None:
    await say_iq(ctx)


BURP_MESSAGES: tuple[str, ...] = (
    "💨 Тихонько икнул-рыгнул — даже муха не заметила.",
    "💨 Слабый рыг на полшишки — соседи не оценили.",
    "💨 Рыгнул так, что задрожали стёкла в квартире!",
    "💨 Рыгнул на {sec} секунд подряд — соседи вызвали МЧС.",
    "💨 Рыгнул с подливой — на футболке осталось пятно.",
    "💨 Рыгнул так, что люстра качнулась.",
    "💨 Абсурдно жёсткий рыг на {sec} секунд — сам испугался!",
    "💨 Рыгнул с подливой и запахом пельменей.",
    "💨 Рыгнул — и эхо разнеслось по всему подъезду.",
    "💨 Рыгнул абсурдно громко, аж уши заложило.",
    "💨 Рыгнул на {sec} секунд — бабушки у подъезда перекрестились.",
    "💨 Рыгнул с подливой — штаны не выдержали.",
    "💨 Пустой рыг — только воздух вышел.",
    "💨 Рыгнул так, что соседи постучали по батареям.",
    "💨 Рыгнул на {sec} секунд с подвыванием.",
    "💨 Издал звук, похожий на трубу, — это был рыг.",
    "💨 Рыгнул так, что кот уехал в другой город.",
    "💨 Твой рыг на {sec} секунд попал в Книгу рекордов!",
    "💨 Рыгнул с подливой — теперь все знают, что ты ел.",
    "💨 Рыгнул и сам себе поаплодировал.",
    "💨 Мощный рыг с подливой — держись подальше от экрана.",
    "💨 Рыгнул один раз, а звук как у трёх.",
)
BURP_COLOR = discord.Color.from_rgb(140, 200, 80)


def format_burp_phrase(phrase: str) -> str:
    if "{sec}" in phrase:
        return phrase.format(sec=random.randint(3, 12))
    return phrase


async def say_burp(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    phrase = format_burp_phrase(random.choice(BURP_MESSAGES))
    total = progress_add(ctx.guild.id, ctx.author.id, "burp", 1)
    text = f"{phrase}\n💨 Всего рыгов: **{total}**"
    await ctx.reply(text, embed=image_embed("ryg"), allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="рыгнуть", description="Рыгнуть и добавить в прогресс")
async def rygnut_cmd(ctx: commands.Context) -> None:
    await say_burp(ctx)


@bot.hybrid_command(name="рыг", description="Рыгнуть и добавить в прогресс")
async def ryg_cmd(ctx: commands.Context) -> None:
    await say_burp(ctx)


@bot.hybrid_command(name="рыгать", description="Рыгнуть и добавить в прогресс")
async def rygat_cmd(ctx: commands.Context) -> None:
    await say_burp(ctx)


def burp_top(guild_id: int, limit: int = 5) -> list[tuple[int, int]]:
    users = PROGRESS.get(str(guild_id), {})
    rows: list[tuple[int, int]] = []
    for uid_raw, entry in users.items():
        if not isinstance(entry, dict):
            continue
        uid = _to_int(uid_raw)
        count = _to_int(entry.get("burp")) or 0
        if uid is not None and count > 0:
            rows.append((uid, count))
    rows.sort(key=lambda item: (-item[1], item[0]))
    return rows[:limit]


def build_burptop_embed(guild: discord.Guild | None, rows: list[tuple[int, int]]) -> discord.Embed:
    embed = discord.Embed(title="💨 Топ-5 — рыгачи", color=BURP_COLOR)
    medals = ("🥇", "🥈", "🥉", "4️⃣", "5️⃣")
    lines: list[str] = []
    for index, (user_id, count) in enumerate(rows[:5]):
        member = guild.get_member(user_id) if guild is not None else None
        if member is not None:
            name = getattr(member, "display_name", None) or member.name
        else:
            name = f"участник {user_id}"
        safe_name = discord.utils.escape_markdown(name)[:32]
        lines.append(f"{medals[index]} **{safe_name}** — {count} раз")
    embed.description = "\n".join(lines)
    embed.set_footer(text=f"Всего рыгавших: {len(burp_top(guild.id, 100000)) if guild else 0}")
    attach_image(embed, "topryg")
    return embed


async def say_burp_top(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    rows = burp_top(ctx.guild.id, 5)
    embed = build_burptop_embed(ctx.guild, rows)
    if not rows:
        embed.description = "Пока никто не рыгал — начни с `!рыгнуть`!"
    await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="топрыгачей", description="Топ-5 по рыганию")
async def toprygachey_cmd(ctx: commands.Context) -> None:
    await say_burp_top(ctx)


@bot.hybrid_command(name="топрыгунов", description="Топ-5 по рыганию")
async def toprygunov_cmd(ctx: commands.Context) -> None:
    await say_burp_top(ctx)


@bot.hybrid_command(name="топрыгал", description="Топ-5 по рыганию")
async def toprygal_cmd(ctx: commands.Context) -> None:
    await say_burp_top(ctx)


@bot.hybrid_command(name="топрыг", description="Топ-5 по рыганию")
async def topryg_cmd(ctx: commands.Context) -> None:
    await say_burp_top(ctx)


FART_MESSAGES: tuple[str, ...] = (
    "💨 Тихо пискнул — как мышка.",
    "💨 Пустил шального пердуна.",
    "💨 Перданул так, что стул зашатался.",
    "💨 Пук с подливой — беги за новыми трусами!",
    "💨 Перданул на {sec} секунд — соседи постучали по батареям!",
    "💨 Такой пук, что люстра качнулась.",
    "💨 Пукал на {sec} секунд без остановки — кот уехал в другой город.",
    "💨 Перданул с подливой и запахом тухлых яиц.",
    "💨 Громкий пук разнёсся по всей квартире.",
    "💨 Легкий ветерок, почти романтика.",
    "💨 Пукнул на {sec} секунд — новый рекорд сервера!",
    "💨 Перданул так, что сработала сигнализация.",
    "💨 Пустой пук — только шум, никакого эффекта.",
    "💨 Перданул с подливой, теперь в чате пахнет.",
    "💨 Ты пукнул на {sec} секунд, аж сам удивился.",
    "💨 Пердёж был такой, что в соседнем доме лампочка мигнула.",
    "💨 Тихо пукнул в общественном транспорте — классика.",
    "💨 Пук на {sec} секунд, и в комнате стало душно.",
    "💨 Перданул знатно — все обернулись.",
    "💨 Слабый пук, но с душой.",
    "💨 Пукнул так, что собака залаяла.",
    "💨 Перданул один раз, а звук как у трёх.",
    "💨 Пук с подливой — держись подальше от экрана.",
    "💨 Ты пустил газ на {sec} секунд — проветривание обязательно!",
)
FART_COLOR = discord.Color.from_rgb(180, 140, 80)


def format_fart_phrase(phrase: str) -> str:
    if "{sec}" in phrase:
        return phrase.format(sec=random.randint(3, 12))
    return phrase


async def say_fart(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    phrase = format_fart_phrase(random.choice(FART_MESSAGES))
    total = progress_add(ctx.guild.id, ctx.author.id, "fart", 1)
    text = f"{phrase}\n💨 Всего пуков: **{total}**"
    await ctx.reply(text, embed=image_embed("puk"), allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="пук", description="Пукнуть и добавить в прогресс")
async def puk_cmd(ctx: commands.Context) -> None:
    await say_fart(ctx)


@bot.hybrid_command(name="пукнуть", description="Пукнуть и добавить в прогресс")
async def puknut_cmd(ctx: commands.Context) -> None:
    await say_fart(ctx)


@bot.hybrid_command(name="пукать", description="Пукнуть и добавить в прогресс")
async def pukat_cmd(ctx: commands.Context) -> None:
    await say_fart(ctx)


@bot.hybrid_command(name="пуки", description="Пукнуть и добавить в прогресс")
async def puki_cmd(ctx: commands.Context) -> None:
    await say_fart(ctx)


@bot.hybrid_command(name="пердануть", description="Пукнуть и добавить в прогресс")
async def perdanut_cmd(ctx: commands.Context) -> None:
    await say_fart(ctx)


@bot.hybrid_command(name="пёрнуть", description="Пукнуть и добавить в прогресс")
async def pyornut_cmd(ctx: commands.Context) -> None:
    await say_fart(ctx)


@bot.hybrid_command(name="пернуть", description="Пукнуть и добавить в прогресс")
async def pernut_cmd(ctx: commands.Context) -> None:
    await say_fart(ctx)


def fart_top(guild_id: int, limit: int = 5) -> list[tuple[int, int]]:
    users = PROGRESS.get(str(guild_id), {})
    rows: list[tuple[int, int]] = []
    for uid_raw, entry in users.items():
        if not isinstance(entry, dict):
            continue
        uid = _to_int(uid_raw)
        count = _to_int(entry.get("fart")) or 0
        if uid is not None and count > 0:
            rows.append((uid, count))
    rows.sort(key=lambda item: (-item[1], item[0]))
    return rows[:limit]


def build_farttop_embed(guild: discord.Guild | None, rows: list[tuple[int, int]]) -> discord.Embed:
    embed = discord.Embed(title="💨 Топ-5 — пердуны", color=FART_COLOR)
    medals = ("🥇", "🥈", "🥉", "4️⃣", "5️⃣")
    lines: list[str] = []
    for index, (user_id, count) in enumerate(rows[:5]):
        member = guild.get_member(user_id) if guild is not None else None
        if member is not None:
            name = getattr(member, "display_name", None) or member.name
        else:
            name = f"участник {user_id}"
        safe_name = discord.utils.escape_markdown(name)[:32]
        lines.append(f"{medals[index]} **{safe_name}** — {count} раз")
    embed.description = "\n".join(lines)
    embed.set_footer(text=f"Всего пукавших: {len(fart_top(guild.id, 100000)) if guild else 0}")
    attach_image(embed, "toppuk")
    return embed


async def say_fart_top(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    rows = fart_top(ctx.guild.id, 5)
    embed = build_farttop_embed(ctx.guild, rows)
    if not rows:
        embed.description = "Пока никто не пукал — начни с `!пук`!"
    await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="топпердунов", description="Топ-5 по пукам")
async def topperdunov_cmd(ctx: commands.Context) -> None:
    await say_fart_top(ctx)


@bot.hybrid_command(name="топпукальщиков", description="Топ-5 по пукам")
async def toppukalshchikov_cmd(ctx: commands.Context) -> None:
    await say_fart_top(ctx)


@bot.hybrid_command(name="топпуканов", description="Топ-5 по пукам")
async def toppukanov_cmd(ctx: commands.Context) -> None:
    await say_fart_top(ctx)


@bot.hybrid_command(name="топпуков", description="Топ-5 по пукам")
async def toppukov_cmd(ctx: commands.Context) -> None:
    await say_fart_top(ctx)


@bot.hybrid_command(name="топпердуняр", description="Топ-5 по пукам")
async def topperdunyar_cmd(ctx: commands.Context) -> None:
    await say_fart_top(ctx)


@bot.hybrid_command(name="топпердунщиков", description="Топ-5 по пукам")
async def topperdunshchikov_cmd(ctx: commands.Context) -> None:
    await say_fart_top(ctx)


# ═══════════════════════ ⚔️ ДУЭЛЬ ═══════════════════════
DUEL_TIMEOUT = 60.0
DUEL_COLOR = discord.Color.from_rgb(255, 196, 0)
DUEL_MISS_COLOR = discord.Color.from_rgb(255, 140, 0)
DUEL_GRAY = discord.Color.from_rgb(110, 113, 125)
DUEL_BUSY: set[tuple[int, int]] = set()


def _duel_name(member: Any) -> str:
    name = getattr(member, "display_name", None) or getattr(member, "name", None) or f"участник {getattr(member, 'id', '?')}"
    return discord.utils.escape_markdown(str(name))[:32]


def _duel_busy(guild_id: int, user_id: int) -> bool:
    return (guild_id, user_id) in DUEL_BUSY


def _duel_release(duel: "DuelState") -> None:
    DUEL_BUSY.discard((duel.guild.id, duel.challenger.id))
    DUEL_BUSY.discard((duel.guild.id, duel.target.id))


class DuelState:
    def __init__(
        self,
        guild: discord.Guild,
        channel: Any,
        challenger: Any,
        target: Any,
        bet: int,
    ) -> None:
        self.guild = guild
        self.channel = channel
        self.challenger = challenger
        self.target = target
        self.bet = bet
        self.stage = "pending"  # pending -> shooting -> finished / declined / expired / cancelled
        self.order: list[Any] = [target, challenger]
        self.turn_index = 0
        self.winner_id: int | None = None
        self.uid = f"{int(time.time() * 1000) % 10_000_000}{random.randint(1000, 9999)}"
        self.message: Any = None

    def shooter(self) -> Any:
        return self.order[self.turn_index]

    def opponent(self) -> Any:
        return self.order[1 - self.turn_index]


def parse_duel_bet(raw: Any, balance: int) -> tuple[int | None, str]:
    cleaned = str(raw if raw is not None else "").strip().replace(" ", "").replace("_", "").replace("ё", "е")
    if not cleaned:
        return 0, ""
    word = cleaned.casefold()
    if word in ("все", "всё"):
        if balance <= 0:
            return None, (
                "⚔️ Для ставки «всё» нужны обезьянки на счету — "
                f"сейчас наличных: **{format_monkeys(balance)}**."
            )
        return balance, ""
    amount = _to_int(cleaned)
    if amount is None or amount <= 0:
        return None, "⚔️ Ставка должна быть целым числом обезьянок или «всё» — например, `!дуэль @ник 100`."
    return amount, ""


def build_duel_challenge_embed(duel: DuelState) -> discord.Embed:
    challenger_name = _duel_name(duel.challenger)
    target_name = _duel_name(duel.target)
    bet_line = (
        f"💰 Ставка: **{format_monkeys(duel.bet)}** — победитель забирает всё!"
        if duel.bet > 0
        else "💰 Ставка: **без ставки** — сражаемся за честь и славу!"
    )
    embed = discord.Embed(
        title="⚔️ Дуэль! Брошена перчатка!",
        description=(
            f"**{challenger_name}** вызывает **{target_name}** на дуэль!\n"
            f"{bet_line}\n\n"
            f"⏳ У **{target_name}** есть **{int(DUEL_TIMEOUT)} секунд**, чтобы принять вызов.\n"
            f"Нажимать кнопки может только **{target_name}**."
        ),
        color=DUEL_COLOR,
    )
    attach_image(embed, "duel")
    return embed


def build_duel_shot_embed(duel: DuelState) -> discord.Embed:
    shooter = duel.shooter()
    other = duel.opponent()
    bet_line = (
        f"💰 На кону: **{format_monkeys(duel.bet)}**"
        if duel.bet > 0
        else "💰 Дуэль без ставки"
    )
    embed = discord.Embed(
        title="🔫 Дуэль началась!",
        description=(
            f"**{_duel_name(duel.challenger)}** ⚔️ **{_duel_name(duel.target)}**\n"
            f"{bet_line}\n\n"
            f"🎯 Сейчас стреляет **{_duel_name(shooter)}**!\n"
            f"Жми «Выстрел» — и посмотрим, попадёшь ли ты в **{_duel_name(other)}**."
        ),
        color=DUEL_COLOR,
    )
    attach_image(embed, "duel")
    return embed


def build_duel_miss_embed(duel: DuelState, shooter: Any) -> discord.Embed:
    other = duel.opponent()
    embed = discord.Embed(
        title="💨 Промах!",
        description=(
            f"🔫 **{_duel_name(shooter)}** жмёт на курок...\n"
            "💨 Пуля ушла в молоко!\n\n"
            f"🎯 Теперь стреляет **{_duel_name(other)}**!"
        ),
        color=DUEL_MISS_COLOR,
    )
    attach_image(embed, "duel")
    return embed


def build_duel_win_embed(duel: DuelState, winner: Any, loser: Any, winner_balance: int | None, loser_balance: int | None) -> discord.Embed:
    description = (
        f"🔫 **{_duel_name(winner)}** стреляет...\n"
        f"💥 **Точное попадание!** **{_duel_name(loser)}** повержен(а).\n\n"
        f"🏆 Победитель: **{_duel_name(winner)}**"
    )
    if duel.bet > 0:
        description += (
            f"\n💰 **{_duel_name(winner)}** забирает у **{_duel_name(loser)}** **{format_monkeys(duel.bet)}**!"
            f"\n🐵 Баланс {_duel_name(winner)}: **{format_monkeys(winner_balance or 0)}**"
            f"\n🐵 Баланс {_duel_name(loser)}: **{format_monkeys(loser_balance or 0)}**"
        )
    else:
        description += "\n🎖️ Дуэль без ставки — победитель забирает только славу!"
    embed = discord.Embed(title="🏆 Победа в дуэли!", description=description, color=discord.Color.green())
    attach_image(embed, "duel")
    return embed


def build_duel_expired_embed(duel: DuelState, reason: str = "expired") -> discord.Embed:
    target_name = _duel_name(duel.target)
    challenger_name = _duel_name(duel.challenger)
    if reason == "declined":
        description = (
            f"**{target_name}** отказался от дуэли. "
            f"**{challenger_name}** победил без единого выстрела!"
        )
        title = "🏳️ Дуэль отменена"
    elif reason == "cancelled":
        description = "У одного из дуэлянтов не хватило обезьянок на ставку — дуэль отменена."
        title = "⚔️ Дуэль отменена"
    else:
        description = (
            f"**{target_name}** так и не принял(а) вызов от **{challenger_name}**. "
            "Время вышло — предложение о дуэли истекло!"
        )
        title = "⌛ Время вышло!"
    embed = discord.Embed(title=title, description=description, color=DUEL_GRAY)
    attach_image(embed, "duel")
    return embed


class DuelChallengeView(discord.ui.View):
    def __init__(self, duel: DuelState) -> None:
        super().__init__(timeout=DUEL_TIMEOUT)
        self.duel = duel
        self.message: Any = None
        self.accept_button = discord.ui.Button(
            label="✅ Принять",
            style=discord.ButtonStyle.success,
            custom_id=f"duel:{duel.uid}:accept",
        )
        self.decline_button = discord.ui.Button(
            label="❌ Отказаться",
            style=discord.ButtonStyle.danger,
            custom_id=f"duel:{duel.uid}:decline",
        )
        self.accept_button.callback = self.on_accept
        self.decline_button.callback = self.on_decline
        self.add_item(self.accept_button)
        self.add_item(self.decline_button)

    async def _not_target(self, interaction: discord.Interaction) -> None:
        text = (
            f"⛔ Это не твоя дуэль! Кнопки может нажимать только "
            f"**{_duel_name(self.duel.target)}**."
        )
        try:
            await interaction.response.send_message(text, ephemeral=True)
        except discord.HTTPException:
            pass

    async def on_accept(self, interaction: discord.Interaction) -> None:
        duel = self.duel
        if interaction.user.id != duel.target.id:
            await self._not_target(interaction)
            return
        if duel.stage != "pending":
            try:
                await interaction.response.send_message("Эта дуэль уже неактуальна.", ephemeral=True)
            except discord.HTTPException:
                pass
            return
        if duel.bet > 0:
            challenger_balance = balance_get(duel.guild.id, duel.challenger.id)
            target_balance = balance_get(duel.guild.id, duel.target.id)
            if challenger_balance < duel.bet or target_balance < duel.bet:
                duel.stage = "cancelled"
                self.stop()
                _duel_release(duel)
                await interaction.response.edit_message(
                    content="", embed=build_duel_expired_embed(duel, "cancelled"), view=None
                )
                return
        self.stop()
        duel.stage = "shooting"
        duel.order = [duel.target, duel.challenger]
        duel.turn_index = 0
        duel.winner_id = duel.target.id if random.random() < 0.5 else duel.challenger.id
        await interaction.response.edit_message(
            content="", embed=build_duel_shot_embed(duel), view=DuelShotView(duel)
        )

    async def on_decline(self, interaction: discord.Interaction) -> None:
        duel = self.duel
        if interaction.user.id != duel.target.id:
            await self._not_target(interaction)
            return
        if duel.stage != "pending":
            try:
                await interaction.response.send_message("Эта дуэль уже неактуальна.", ephemeral=True)
            except discord.HTTPException:
                pass
            return
        duel.stage = "declined"
        self.stop()
        _duel_release(duel)
        await interaction.response.edit_message(
            content="", embed=build_duel_expired_embed(duel, "declined"), view=None
        )

    async def on_timeout(self) -> None:
        duel = self.duel
        if duel.stage != "pending":
            return
        duel.stage = "expired"
        _duel_release(duel)
        message = self.message or duel.message
        if message is None:
            return
        try:
            await message.edit(content="", embed=build_duel_expired_embed(duel, "expired"), view=None)
        except (discord.HTTPException, discord.NotFound):
            pass


class DuelShotView(discord.ui.View):
    def __init__(self, duel: DuelState) -> None:
        super().__init__(timeout=None)
        self.duel = duel
        self.message: Any = None
        self.shoot_button = discord.ui.Button(
            label="🔫 Выстрел",
            style=discord.ButtonStyle.danger,
            custom_id=f"duel:{duel.uid}:shoot:{duel.turn_index}",
        )
        self.shoot_button.callback = self.on_shoot
        self.add_item(self.shoot_button)

    async def on_shoot(self, interaction: discord.Interaction) -> None:
        duel = self.duel
        shooter = duel.shooter()
        other = duel.opponent()
        if interaction.user.id != shooter.id:
            try:
                await interaction.response.send_message(
                    f"⛔ Сейчас не твой ход! Стреляет **{_duel_name(shooter)}**.",
                    ephemeral=True,
                )
            except discord.HTTPException:
                pass
            return
        if duel.stage != "shooting":
            try:
                await interaction.response.send_message("Дуэль уже завершена.", ephemeral=True)
            except discord.HTTPException:
                pass
            return
        self.stop()
        if shooter.id == duel.winner_id:
            duel.stage = "finished"
            _duel_release(duel)
            winner_balance = None
            loser_balance = None
            if duel.bet > 0:
                loser_balance = balance_add(duel.guild.id, other.id, -duel.bet, allow_negative=True)
                winner_balance = balance_add(duel.guild.id, shooter.id, duel.bet)
            embed = build_duel_win_embed(duel, shooter, other, winner_balance, loser_balance)
            await interaction.response.edit_message(content="", embed=embed, view=None)
        else:
            duel.turn_index += 1
            embed = build_duel_miss_embed(duel, shooter)
            await interaction.response.edit_message(content="", embed=embed, view=DuelShotView(duel))


async def say_duel(ctx: commands.Context, target_raw: str = "", bet_raw: str = "") -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    target_text = str(target_raw or "").strip()
    if not target_text:
        await ctx.reply(
            "⚔️ Напиши, кого вызвать на дуэль: `!дуэль @ник 100` (ставка необязательна) или `!дуэль Ник`.",
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    query = normalize_member_query(target_text)
    target = resolve_member_by_query(ctx.guild, target_text)
    if target is None:
        await ctx.reply(
            f"⚔️ Не нашёл участника «{query[:100]}» на сервере.",
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    if target.id == ctx.author.id:
        await ctx.reply("⚔️ Нельзя вызвать на дуэль самого себя! Хотя это было бы эпично...")
        return
    if target.bot:
        await ctx.reply("⚔️ С ботами не дуэлируются — у них же читы! 🤖")
        return
    guild_id = ctx.guild.id
    if _duel_busy(guild_id, ctx.author.id) or _duel_busy(guild_id, target.id):
        await ctx.reply(
            "⚔️ Кто-то из вас уже участвует в другой дуэли — дождитесь её окончания.",
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    challenger_balance = balance_get(guild_id, ctx.author.id)
    bet, error_text = parse_duel_bet(bet_raw, challenger_balance)
    if bet is None:
        await ctx.reply(error_text, allowed_mentions=discord.AllowedMentions.none())
        return
    if bet > 0:
        if challenger_balance < bet:
            await ctx.reply(
                f"🐵 Недостаточно обезьянок для ставки: на счету **{format_monkeys(challenger_balance)}**,"
                f" а ставка — **{format_monkeys(bet)}**.",
                allowed_mentions=discord.AllowedMentions.none(),
            )
            return
        target_balance = balance_get(guild_id, target.id)
        if target_balance < bet:
            await ctx.reply(
                f"⚔️ У **{_duel_name(target)}** недостаточно обезьянок для такой ставки:"
                f" на счету **{format_monkeys(target_balance)}**.",
                allowed_mentions=discord.AllowedMentions.none(),
            )
            return
    DUEL_BUSY.add((guild_id, ctx.author.id))
    DUEL_BUSY.add((guild_id, target.id))
    duel = DuelState(ctx.guild, ctx.channel, ctx.author, target, bet)
    view = DuelChallengeView(duel)
    challenger_name = _duel_name(ctx.author)
    content = f"{target.mention}, тебя вызывает на дуэль **{challenger_name}**! ⚔️"
    try:
        message = await ctx.reply(
            content,
            embed=build_duel_challenge_embed(duel),
            view=view,
            allowed_mentions=discord.AllowedMentions(users=True),
        )
    except discord.HTTPException:
        _duel_release(duel)
        log.exception("Не удалось отправить вызов на дуэль")
        return
    view.message = message
    duel.message = message


@bot.hybrid_command(name="дуэль", description="Вызвать участника на дуэль (со ставкой или без)")
@app_commands.describe(target="Ник или @упоминание соперника", bet="Ставка в обезьянках (необязательно)")
async def duel_cmd(ctx: commands.Context, target: str = "", bet: str = "") -> None:
    await say_duel(ctx, target, bet)


@bot.event
async def on_command_error(ctx: commands.Context, error: commands.CommandError) -> None:
    if isinstance(error, commands.CheckFailure):
        return
    log.error("Ошибка в команде %s: %s", getattr(ctx, "command", None), error)


@bot.tree.error
async def on_app_command_error(interaction: discord.Interaction, error: app_commands.AppCommandError) -> None:
    if isinstance(error, (app_commands.CheckFailure, commands.CheckFailure)):
        return
    log.error("Ошибка в слэш-команде: %s", error)


def main() -> None:
    if not TOKEN:
        raise SystemExit("Не задана переменная окружения DISCORD_TOKEN")
    bot.run(TOKEN)


if __name__ == "__main__":
    main()



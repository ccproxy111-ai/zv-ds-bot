from __future__ import annotations

import asyncio
import base64
import copy
import difflib
import gc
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
STATE_PUBLISH_SECONDS = 300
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


CHANCE_DEFAULTS: dict[str, float] = {
    "robbery_success": 25.0,
    "robbery_fine": 20.0,
    "steal_success": 30.0,
    "casino_win": 40.0,
    "casino_police": 3.5,
    "prediction_bad": 90.0,
    "six_seven_love": 3.0,
    "ticket_drop": 40.0,
    "lottery_win": 30.0,
    "duel_hit": 50.0,
    "mogg_success": 50.0,
    "chat_reply": 3.0,
    "lottery_weight_0": 60.0,
    "lottery_weight_1": 25.0,
    "lottery_weight_2": 5.0,
    "lottery_weight_3": 2.0,
    "lottery_weight_4": 1.0,
    "lottery_weight_5": 0.1,
}
CHANCE_MAX = 100.0
CHANCE_WEIGHT_MAX = 1000.0


def normalize_chances(raw: Any) -> dict[str, float]:
    """Шансы команд в процентах (настраиваются на сайте в settings.json → chances)."""
    out: dict[str, float] = {}
    if not isinstance(raw, dict):
        return out
    for key, value in raw.items():
        name = str(key).strip()
        if name not in CHANCE_DEFAULTS:
            continue
        try:
            number = float(str(value).replace(",", "."))
        except (TypeError, ValueError):
            continue
        if not math.isfinite(number):
            continue
        limit = CHANCE_WEIGHT_MAX if name.startswith("lottery_weight_") else CHANCE_MAX
        out[name] = round(max(0.0, min(limit, number)), 2)
    return out


def chance_get(guild_id: int | None, key: str) -> float:
    default = CHANCE_DEFAULTS.get(key, 0.0)
    if guild_id is None:
        return default
    try:
        raw = (guild_config(int(guild_id)).get("chances") or {}).get(key)
    except Exception:
        return default
    if raw is None:
        return default
    try:
        number = float(raw)
    except (TypeError, ValueError):
        return default
    return number if math.isfinite(number) and number >= 0 else default


def normalize_delete_commands(raw: Any) -> dict[str, bool]:
    """Каналы, где любые сообщения на «!» и «/» удаляются без ответа: {channel_id: true}."""
    out: dict[str, bool] = {}
    if isinstance(raw, dict):
        for cid_raw, flag in raw.items():
            cid = _to_int(cid_raw)
            if cid is not None and flag:
                out[str(cid)] = True
    elif isinstance(raw, list):
        for item in raw:
            cid = _to_int(item)
            if cid is not None:
                out[str(cid)] = True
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
# Основной чат и канал, куда идти за командами (для приватной подсказки)
MAIN_CHAT_ID = 1476683944257654894
MAIN_CHAT_GUILD_ID = 1476682023534854256
COMMANDS_CHANNEL_ID = 1495521312825933976
# Бот работает только на основном сервере и тестовом «Сервер медузойд».
ALLOWED_GUILD_IDS: frozenset[int] = frozenset({1476682023534854256, 1585253400541401131})
MAIN_GUILD_ID = 1476682023534854256
MAIN_GUILD = discord.Object(id=MAIN_GUILD_ID)
MAIN_CHAT_COMMAND_REPLY_TEMPLATE = "Чтобы прописывать команды, зайди в чат {channel}"


# Картинки к командам лежат в репозитории (images/pixelart/) и раздаются через GitHub Pages.
# Отдельная папка pixelart — чтобы Discord и браузер сразу подтянули новые пиксель-арт версии.
# Бот хранит только URL — сами файлы не качаются: 0 байт оперативки и диска бота.
IMAGES_BASE_URL = os.getenv("IMAGES_BASE_URL", "https://ccproxy111-ai.github.io/zv-ds-bot/images/pixelart").rstrip("/")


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
        "delete_commands": normalize_delete_commands(src.get("delete_commands")),
        "chances": normalize_chances(src.get("chances")),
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


MAX_BOOST_STARS = 5
MAX_LOVUN_STARS = 2

TRASH_MIN_GRAMS = 100
TRASH_MAX_GRAMS = 5000
TRASH_SELL_GRAMS = 100
TRASH_SELL_MONKEYS = 10

LOVUN_ITEMS: tuple[dict[str, Any], ...] = (
    {"id": "petukh", "name": "Петух", "emoji": "🐓", "image": "lovun_petukh", "price": 5000, "rate": 1,
     "desc": "Боевой петух-ловун: кукарекает, клюёт и тащит добычу."},
    {"id": "sobaka", "name": "Собака", "emoji": "🐕", "image": "lovun_sobaka", "price": 15000, "rate": 3,
     "desc": "Верный пёс-ловун: нюхом чует обезьянок и приносит их в зубах."},
    {"id": "orel", "name": "Орёл", "emoji": "🦅", "image": "lovun_orel", "price": 100000, "rate": 10,
     "desc": "Зоркий орёл-ловун: с высоты замечает добычу и сбрасывает её тебе."},
    {"id": "drakon", "name": "Дракон", "emoji": "🐉", "image": "lovun_drakon", "price": 1000000, "rate": 100,
     "desc": "Легендарный дракон-ловун: сжигает преграды и приносит горы обезьянок."},
)
LOVUN_IDS: tuple[str, ...] = tuple(item["id"] for item in LOVUN_ITEMS)
LOVUN_BY_ID: dict[str, dict[str, Any]] = {item["id"]: item for item in LOVUN_ITEMS}

BOOST_ITEMS: tuple[dict[str, Any], ...] = (
    {"id": "casino", "name": "Ёбаный рот, этого казино", "emoji": "🎰", "image": "boost_casino",
     "price": 100000, "bonus": 0.10, "step": 0.05, "upgrade_base": 150000, "upgrade_step": 150000,
     "desc": "Повышает шанс выигрыша в казино."},
    {"id": "thief", "name": "Прирождённый вор", "emoji": "🥷", "image": "boost_thief",
     "price": 500000, "bonus": 0.10, "step": 0.05, "upgrade_base": 100000, "upgrade_step": 100000,
     "desc": "Повышает шанс удачной кражи и ограбления банка."},
    {"id": "sniper", "name": "Меткий стрелок", "emoji": "🎯", "image": "boost_sniper",
     "price": 150000, "bonus": 0.10, "step": 0.02, "upgrade_base": 50000, "upgrade_step": 50000,
     "desc": "Повышает шанс попадания на выстреле в дуэли."},
)
BOOST_IDS: tuple[str, ...] = tuple(item["id"] for item in BOOST_ITEMS)
BOOST_BY_ID: dict[str, dict[str, Any]] = {item["id"]: item for item in BOOST_ITEMS}

RIGHT_ITEMS: tuple[dict[str, Any], ...] = (
    {"id": "slowmode", "name": "Защита от медленного режима", "emoji": "🛡️", "image": "right_slowmode",
     "price": 7777, "desc": "Убирает медленный режим у человека — можно писать без задержки."},
    {"id": "private_1", "name": "Доступ в голосовой канал «Приват - 1»", "emoji": "🔑", "image": "right_private1",
     "price": 33333, "desc": ""},
)
RIGHT_IDS: tuple[str, ...] = tuple(item["id"] for item in RIGHT_ITEMS)
RIGHT_BY_ID: dict[str, dict[str, Any]] = {item["id"]: item for item in RIGHT_ITEMS}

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


PROGRESS: dict[str, dict[str, dict[str, Any]]] = {}
PROGRESS_SHA: str | None = None
PROGRESS_DIRTY = False
PROGRESS_VERSION = 0
PROGRESS_LOADED = not REMOTE

WORK_LEVEL_MAX = 5
WORK_LEVEL_QUOTA: dict[int, int] = {1: 30, 2: 40, 3: 50, 4: 75, 5: 100}
WORK_LEVEL_MULT: dict[int, int] = {1: 1, 2: 2, 3: 5, 4: 10, 5: 30}

PROGRESS_INT_KEYS: tuple[str, ...] = ("work_quota", "work_level", "poop", "bank", "jerk", "pee", "burp", "fart", "trash", "weight", "tickets", "brawl_trophies")


def _empty_progress_entry() -> dict[str, Any]:
    return {
        "work_quota": 0, "work_level": 1, "poop": 0, "bank": 0, "jerk": 0, "pee": 0, "burp": 0, "fart": 0, "trash": 0, "weight": 0, "tickets": 0, "brawl_trophies": 0,
        "catchers": [], "lovun_stars": {}, "boosts": {}, "rights": [],
        "catcher_pending": 0.0, "catcher_last": 0.0, "catcher_total": 0,
    }


def _progress_entry_empty(entry: dict[str, Any]) -> bool:
    if any(key != "work_level" and int(entry.get(key, 0) or 0) > 0 for key in PROGRESS_INT_KEYS):
        return False
    if int(entry.get("work_level", 1) or 1) > 1:
        return False
    if entry.get("catchers") or entry.get("lovun_stars") or entry.get("boosts") or entry.get("rights"):
        return False
    if int(entry.get("catcher_total", 0) or 0) > 0:
        return False
    if float(entry.get("catcher_pending", 0.0) or 0.0) > 0:
        return False
    return True


def normalize_progress(raw: Any) -> dict[str, dict[str, dict[str, Any]]]:
    out: dict[str, dict[str, dict[str, Any]]] = {}
    if not isinstance(raw, dict):
        return out
    for gid, users in raw.items():
        if not isinstance(users, dict):
            continue
        clean: dict[str, dict[str, Any]] = {}
        for uid, entry in users.items():
            if not isinstance(entry, dict):
                continue
            item: dict[str, Any] = {key: max(0, _to_int(entry.get(key)) or 0) for key in PROGRESS_INT_KEYS}
            item["work_level"] = max(1, min(WORK_LEVEL_MAX, _to_int(entry.get("work_level")) or 1))
            catchers_raw = entry.get("catchers")
            catchers: list[str] = []
            if isinstance(catchers_raw, list):
                for cid in catchers_raw:
                    if isinstance(cid, str) and cid in LOVUN_BY_ID and cid not in catchers:
                        catchers.append(cid)
            lovun_stars: dict[str, int] = {}
            stars_raw = entry.get("lovun_stars")
            for cid in catchers:
                level = 1
                if isinstance(stars_raw, dict):
                    level = _to_int(stars_raw.get(cid)) or 1
                lovun_stars[cid] = max(1, min(MAX_LOVUN_STARS, level))
            rights: list[str] = []
            rights_raw = entry.get("rights")
            if isinstance(rights_raw, list):
                for rid in rights_raw:
                    if isinstance(rid, str) and rid in RIGHT_BY_ID and rid not in rights:
                        rights.append(rid)
            boosts_raw = entry.get("boosts")
            boosts: dict[str, int] = {}
            if isinstance(boosts_raw, dict):
                for bid, lvl in boosts_raw.items():
                    if bid in BOOST_BY_ID:
                        level = max(0, min(MAX_BOOST_STARS, _to_int(lvl) or 0))
                        if level > 0:
                            boosts[bid] = level
            try:
                pending = float(entry.get("catcher_pending") or 0.0)
            except (TypeError, ValueError):
                pending = 0.0
            if not math.isfinite(pending) or pending < 0:
                pending = 0.0
            try:
                last = float(entry.get("catcher_last") or 0.0)
            except (TypeError, ValueError):
                last = 0.0
            if not math.isfinite(last) or last < 0:
                last = 0.0
            total = max(0, _to_int(entry.get("catcher_total")) or 0)
            item["catchers"] = catchers
            item["lovun_stars"] = lovun_stars
            item["boosts"] = boosts
            item["rights"] = rights
            item["catcher_pending"] = round(pending, 6)
            item["catcher_last"] = last
            item["catcher_total"] = total
            if not _progress_entry_empty(item):
                clean[str(uid)] = item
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


def _progress_ensure(guild_id: int, user_id: int) -> dict[str, Any]:
    gid, uid = str(guild_id), str(user_id)
    users = PROGRESS.setdefault(gid, {})
    entry = users.get(uid)
    if not isinstance(entry, dict):
        entry = _empty_progress_entry()
        users[uid] = entry
    for key in PROGRESS_INT_KEYS:
        if key == "work_level":
            entry["work_level"] = max(1, min(WORK_LEVEL_MAX, _to_int(entry.get(key)) or 1))
        else:
            entry[key] = max(0, _to_int(entry.get(key)) or 0)
    entry.setdefault("catchers", [])
    entry.setdefault("lovun_stars", {})
    entry.setdefault("boosts", {})
    entry.setdefault("rights", [])
    entry.setdefault("catcher_pending", 0.0)
    entry.setdefault("catcher_last", 0.0)
    entry.setdefault("catcher_total", 0)
    return entry


def mark_progress_dirty() -> None:
    global PROGRESS_DIRTY, PROGRESS_VERSION
    PROGRESS_DIRTY = True
    PROGRESS_VERSION += 1
    if not REMOTE:
        save_local_progress()
        PROGRESS_DIRTY = False


def progress_get(guild_id: int, user_id: int) -> dict[str, Any]:
    entry = PROGRESS.get(str(guild_id), {}).get(str(user_id))
    if isinstance(entry, dict):
        for key in PROGRESS_INT_KEYS:
            if key == "work_level":
                entry["work_level"] = max(1, min(WORK_LEVEL_MAX, _to_int(entry.get(key)) or 1))
            else:
                entry.setdefault(key, 0)
        entry.setdefault("catchers", [])
        entry.setdefault("lovun_stars", {})
        entry.setdefault("boosts", {})
        entry.setdefault("rights", [])
        entry.setdefault("catcher_pending", 0.0)
        entry.setdefault("catcher_last", 0.0)
        entry.setdefault("catcher_total", 0)
        return entry
    return _empty_progress_entry()


def progress_set(guild_id: int, user_id: int, key: str, value: int) -> None:
    global PROGRESS_DIRTY, PROGRESS_VERSION
    gid, uid = str(guild_id), str(user_id)
    entry = _progress_ensure(guild_id, user_id)
    entry[key] = max(0, int(value))
    users = PROGRESS[gid]
    if _progress_entry_empty(entry):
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


def weight_get(guild_id: int, user_id: int) -> int:
    entry = PROGRESS.get(str(guild_id), {}).get(str(user_id))
    if isinstance(entry, dict):
        return max(0, _to_int(entry.get("weight")) or 0)
    return 0


def weight_top(guild_id: int, limit: int = 5) -> list[tuple[int, int]]:
    users = PROGRESS.get(str(guild_id), {})
    rows: list[tuple[int, int]] = []
    for uid_raw, entry in users.items():
        if not isinstance(entry, dict):
            continue
        uid = _to_int(uid_raw)
        grams = _to_int(entry.get("weight")) or 0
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


# ===================== БИЗНЕСЫ =====================

BUSINESS_MAX_STARS = 5
BUSINESS_PRICE = 100_000
BUSINESS_NAME_MAX = 40
BUSINESS_LEVEL_INCOME: tuple[int, ...] = (100, 500, 1_000, 5_000, 10_000)
BUSINESS_UPGRADE_PRICES: tuple[int, ...] = (250_000, 500_000, 750_000, 1_000_000)
BUSINESS_ITEMS: tuple[dict[str, Any], ...] = (
    {
        "id": "pizza", "emoji": "🍕", "name": "Пицца",
        "desc": "Классическая пиццерия — от забегаловки у дороги до мега ресторана.",
        "careers": ("Забегаловка", "Пиццерия", "Ресторан", "Сеть ресторанов", "Мега ресторан"),
    },
    {
        "id": "taxi", "emoji": "🚕", "name": "Такси",
        "desc": "Городское такси — от частного извозчика до мега такси-империи.",
        "careers": ("Бомбила", "Диспетчерская", "Таксопарк", "Транспортная компания", "Мега такси-империя"),
    },
    {
        "id": "pool", "emoji": "🏊", "name": "Бассейн",
        "desc": "Водный бизнес — от надувного бассейна во дворе до мега аквакурорта.",
        "careers": ("Надувной бассейн", "Дворовый бассейн", "Спорткомплекс", "Аквапарк", "Мега аквакурорт"),
    },
    {
        "id": "barber", "emoji": "💈", "name": "Барбершоп",
        "desc": "Стильный бизнес — от кресла у подъезда до мега бьюти-холдинга.",
        "careers": ("Кресло у подъезда", "Барбершоп", "Салон красоты", "Сеть салонов", "Мега бьюти-холдинг"),
    },
)
BUSINESS_BY_ID: dict[str, dict[str, Any]] = {item["id"]: item for item in BUSINESS_ITEMS}

BUSINESSES_PATH = os.getenv("BUSINESSES_PATH", "businesses.json").strip() or "businesses.json"
BUSINESSES_LOCAL_PATH = Path(os.getenv("BUSINESSES_LOCAL_PATH", "data/businesses.json"))
BUSINESSES: dict[str, dict[str, dict[str, Any]]] = {}
BUSINESSES_SHA: str | None = None
BUSINESSES_ETAG: str | None = None
BUSINESSES_DIRTY = False
BUSINESSES_VERSION = 0
BUSINESSES_LOADED = not REMOTE


def normalize_businesses(raw: Any) -> dict[str, dict[str, dict[str, Any]]]:
    out: dict[str, dict[str, dict[str, Any]]] = {}
    if not isinstance(raw, dict):
        return out
    for gid, users in raw.items():
        if not isinstance(users, dict):
            continue
        clean: dict[str, dict[str, Any]] = {}
        for uid, entry in users.items():
            if not isinstance(entry, dict):
                continue
            biz_id = str(entry.get("type") or entry.get("id") or "").strip()
            if biz_id not in BUSINESS_BY_ID:
                continue
            name = " ".join(str(entry.get("name") or "").split())[:BUSINESS_NAME_MAX]
            if not name:
                name = BUSINESS_BY_ID[biz_id]["name"]
            level = max(1, min(BUSINESS_MAX_STARS, _to_int(entry.get("level")) or 1))
            try:
                accrued = float(entry.get("accrued") or 0.0)
            except (TypeError, ValueError):
                accrued = 0.0
            if not math.isfinite(accrued) or accrued < 0:
                accrued = 0.0
            try:
                last = float(entry.get("last") or 0.0)
            except (TypeError, ValueError):
                last = 0.0
            if not math.isfinite(last) or last < 0:
                last = 0.0
            total = max(0, _to_int(entry.get("total")) or 0)
            clean[str(uid)] = {
                "type": biz_id,
                "name": name,
                "level": level,
                "accrued": round(accrued, 6),
                "last": last,
                "total": total,
            }
        if clean:
            out[str(gid)] = clean
    return out


def load_local_businesses() -> None:
    BUSINESSES.clear()
    try:
        if not BUSINESSES_LOCAL_PATH.exists():
            return
        data = json.loads(BUSINESSES_LOCAL_PATH.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        log.warning("Не удалось прочитать %s, бизнесы начинаю с пустых", BUSINESSES_LOCAL_PATH)
        return
    BUSINESSES.update(normalize_businesses(data))


def save_local_businesses() -> bool:
    if REMOTE:
        return False
    try:
        BUSINESSES_LOCAL_PATH.parent.mkdir(parents=True, exist_ok=True)
        tmp = BUSINESSES_LOCAL_PATH.with_suffix(".tmp")
        tmp.write_text(json.dumps(BUSINESSES, ensure_ascii=False, sort_keys=True, indent=2), encoding="utf-8")
        tmp.replace(BUSINESSES_LOCAL_PATH)
        return True
    except OSError:
        log.exception("Не удалось сохранить локальные бизнесы в %s", BUSINESSES_LOCAL_PATH)
        return False


if not REMOTE:
    load_local_businesses()


def mark_businesses_dirty() -> None:
    global BUSINESSES_DIRTY, BUSINESSES_VERSION
    BUSINESSES_DIRTY = True
    BUSINESSES_VERSION += 1
    if not REMOTE:
        save_local_businesses()
        BUSINESSES_DIRTY = False


async def load_businesses_remote() -> None:
    global BUSINESSES_SHA, BUSINESSES_ETAG, BUSINESSES_LOADED
    if bot.store is None:
        return
    try:
        text, sha, etag, _not_modified = await bot.store.get_file(BUSINESSES_PATH)
    except Exception:
        log.exception("Не удалось прочитать %s из GitHub", BUSINESSES_PATH)
        return
    BUSINESSES_SHA = sha
    BUSINESSES_ETAG = etag
    if text:
        try:
            data = json.loads(text)
        except json.JSONDecodeError:
            log.error("%s содержит некорректный JSON — оставляю текущие бизнесы", BUSINESSES_PATH)
            return
        BUSINESSES.clear()
        BUSINESSES.update(normalize_businesses(data))
    BUSINESSES_LOADED = True
    log.info("Бизнесы загружены (серверов: %d)", len(BUSINESSES))


async def save_businesses_remote(force: bool = False) -> bool:
    global BUSINESSES_SHA, BUSINESSES_ETAG, BUSINESSES_DIRTY
    if bot.store is None or not BUSINESSES_LOADED:
        return False
    if not BUSINESSES_DIRTY and not force:
        return True
    version = BUSINESSES_VERSION
    text = json.dumps(BUSINESSES, ensure_ascii=False, sort_keys=True, indent=2) + "\n"
    for _attempt in range(2):
        try:
            ok = await bot.store.put_file(BUSINESSES_PATH, text, "Обновление бизнесов", BUSINESSES_SHA)
        except Exception:
            log.exception("Не удалось сохранить бизнесы в GitHub")
            return False
        if ok:
            if BUSINESSES_VERSION == version:
                BUSINESSES_DIRTY = False
            try:
                _text, sha, etag, _not_modified = await bot.store.get_file(BUSINESSES_PATH)
                BUSINESSES_SHA = sha
                BUSINESSES_ETAG = etag
            except Exception:
                pass
            return True
        try:
            _text, sha, etag, _not_modified = await bot.store.get_file(BUSINESSES_PATH)
            BUSINESSES_SHA = sha
            BUSINESSES_ETAG = etag
        except Exception:
            return False
    return False


@tasks.loop(seconds=BALANCES_SAVE_SECONDS)
async def businesses_save_loop() -> None:
    global BUSINESSES_DIRTY
    try:
        if not BUSINESSES_LOADED:
            if REMOTE:
                await load_businesses_remote()
            return
        if BUSINESSES_DIRTY:
            if REMOTE:
                await save_businesses_remote()
            else:
                if save_local_businesses():
                    BUSINESSES_DIRTY = False
    except Exception:
        log.exception("Ошибка сохранения бизнесов")


def business_get(guild_id: int, user_id: int) -> dict[str, Any] | None:
    entry = BUSINESSES.get(str(guild_id), {}).get(str(user_id))
    return entry if isinstance(entry, dict) else None


def business_income(level: int) -> int:
    lvl = max(1, min(BUSINESS_MAX_STARS, int(level or 1)))
    return BUSINESS_LEVEL_INCOME[lvl - 1]


def business_upgrade_price(level: int) -> int | None:
    lvl = max(1, min(BUSINESS_MAX_STARS, int(level or 1)))
    if lvl >= BUSINESS_MAX_STARS:
        return None
    return BUSINESS_UPGRADE_PRICES[lvl - 1]


def business_career(item: dict[str, Any], level: int) -> str:
    lvl = max(1, min(BUSINESS_MAX_STARS, int(level or 1)))
    careers = item.get("careers") or ()
    return str(careers[lvl - 1]) if lvl - 1 < len(careers) else str(item.get("name") or "")


def business_pending(entry: dict[str, Any], now: float | None = None) -> float:
    accrued = float(entry.get("accrued") or 0.0)
    last = float(entry.get("last") or 0.0)
    current = time.time() if now is None else float(now)
    if last > 0 and current > last:
        accrued += business_income(entry.get("level", 1)) * (current - last) / 3600.0
    return max(0.0, accrued)


def _business_settle(entry: dict[str, Any], now: float | None = None) -> float:
    current = time.time() if now is None else float(now)
    pending = business_pending(entry, current)
    entry["accrued"] = round(pending, 6)
    entry["last"] = current
    return pending


def business_display_name(entry: dict[str, Any], level: int | None = None) -> str:
    item = BUSINESS_BY_ID.get(str(entry.get("type") or ""))
    lvl = int(level or entry.get("level") or 1)
    name = discord.utils.escape_markdown(str(entry.get("name") or (item or {}).get("name") or "Бизнес"))
    if item is None:
        return f"Бизнес «{name}»"
    return f"{business_career(item, lvl)} «{name}»"


def buy_business(guild_id: int, user_id: int, biz_id: str, name: str) -> tuple[bool, str]:
    item = BUSINESS_BY_ID.get(str(biz_id or ""))
    if item is None:
        return False, "Такого бизнеса нет."
    clean_name = " ".join(str(name or "").split())[:BUSINESS_NAME_MAX]
    if not clean_name:
        return False, "Напиши название (вывеску) бизнеса — например, «У Пети»."
    if business_get(guild_id, user_id) is not None:
        return False, "У тебя уже есть бизнес — можно иметь только один. Улучшить его можно в `!биз купить`."
    balance = balance_get(guild_id, user_id)
    if balance < BUSINESS_PRICE:
        return False, (
            f"🐵 Недостаточно обезьянок: нужно **{format_monkeys(BUSINESS_PRICE)}**, "
            f"а на счету **{format_monkeys(balance)}**."
        )
    balance_add(guild_id, user_id, -BUSINESS_PRICE)
    entry = {"type": item["id"], "name": clean_name, "level": 1, "accrued": 0.0, "last": time.time(), "total": 0}
    BUSINESSES.setdefault(str(guild_id), {})[str(user_id)] = entry
    mark_businesses_dirty()
    upgrade_price = business_upgrade_price(1)
    return True, (
        f"✅ Куплен бизнес {item['emoji']} **{business_display_name(entry)}** — {shop_stars(1)} (1/{BUSINESS_MAX_STARS})!\n"
        f"⏱ Доход: **{format_monkeys(business_income(1))} в час**.\n"
        f"⬆️ Следующее улучшение: **{format_monkeys(upgrade_price or 0)}**."
    )


def upgrade_business(guild_id: int, user_id: int) -> tuple[bool, str]:
    entry = business_get(guild_id, user_id)
    if entry is None:
        return False, "У тебя ещё нет бизнеса — купи его: `!биз купить`."
    item = BUSINESS_BY_ID.get(str(entry.get("type") or "")) or {"emoji": "🏢", "name": "Бизнес"}
    level = max(1, min(BUSINESS_MAX_STARS, _to_int(entry.get("level")) or 1))
    if level >= BUSINESS_MAX_STARS:
        return False, (
            f"{item['emoji']} **{business_display_name(entry)}** уже улучшен до максимума "
            f"{shop_stars(BUSINESS_MAX_STARS)} ({BUSINESS_MAX_STARS}/{BUSINESS_MAX_STARS})."
        )
    price = business_upgrade_price(level) or 0
    balance = balance_get(guild_id, user_id)
    if balance < price:
        return False, (
            f"🐵 Недостаточно обезьянок: нужно **{format_monkeys(price)}**, "
            f"а на счету **{format_monkeys(balance)}**."
        )
    _business_settle(entry)
    balance_add(guild_id, user_id, -price)
    entry["level"] = level + 1
    mark_businesses_dirty()
    next_price = business_upgrade_price(entry["level"])
    tail = (
        f"⬆️ Следующее улучшение: **{format_monkeys(next_price)}**."
        if next_price is not None else "🏆 Это максимальный уровень бизнеса!"
    )
    return True, (
        f"✅ Бизнес улучшен до {shop_stars(entry['level'])} ({entry['level']}/{BUSINESS_MAX_STARS}) — "
        f"{item['emoji']} **{business_display_name(entry)}**! "
        f"Доход теперь **{format_monkeys(business_income(entry['level']))} в час**. {tail}"
    )


def collect_business(guild_id: int, user_id: int, now: float | None = None) -> tuple[dict[str, Any] | None, int, str | int]:
    entry = business_get(guild_id, user_id)
    if entry is None:
        return None, 0, "У тебя ещё нет бизнеса — купи его: `!биз купить`."
    pending = _business_settle(entry, now)
    amount = int(pending)
    if amount <= 0:
        mark_businesses_dirty()
        return entry, 0, "касса пуста"
    entry["accrued"] = round(pending - amount, 6)
    entry["total"] = int(entry.get("total") or 0) + amount
    new_balance = balance_add(guild_id, user_id, amount)
    mark_businesses_dirty()
    return entry, amount, new_balance


def _replace_config(data: Any) -> None:
    CONFIG.clear()
    if isinstance(data, dict):
        for gid, raw in data.items():
            if isinstance(raw, dict):
                CONFIG[str(gid)] = normalize_guild(raw)


def attachment_kind(attachment: discord.Attachment) -> str:
    ctype = (attachment.content_type or "").lower()
    name = attachment.filename or ""
    dot = name.rfind(".")
    ext = name[dot:].lower() if dot >= 0 else ""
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


def command_blocked_for_channel(cfg: dict[str, Any], channel: Any, name: str) -> bool:
    """Быстрая проверка одной команды без создания множества (горячий путь on_message)."""
    cid = channel.parent_id if isinstance(channel, discord.Thread) else getattr(channel, "id", None)
    if cid is None:
        return False
    blocks = cfg.get("blocked_commands") or {}
    names = blocks.get(str(cid))
    if not isinstance(names, list):
        return False
    return str(name).casefold() in names


def delete_commands_for_channel(cfg: dict[str, Any], channel: Any) -> bool:
    """True, если в канале/ветке любые сообщения на «!» и «/» удаляются без ответа."""
    cid = channel.parent_id if isinstance(channel, discord.Thread) else getattr(channel, "id", None)
    if cid is None:
        return False
    flags = cfg.get("delete_commands") or {}
    return bool(flags.get(str(cid)))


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
        # Минимальные интенты: только то, что реально нужно боту — меньше событий и памяти
        intents = discord.Intents.none()
        intents.guilds = True
        intents.guild_messages = True
        intents.message_content = True
        intents.members = True
        super().__init__(
            command_prefix="!",
            intents=intents,
            help_command=None,
            max_messages=None,
            case_insensitive=True,
        )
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
            site_tasks_loop.start()
        persist_loop.start()
        maintenance_loop.start()

    async def _leave_disallowed_guilds(self) -> None:
        for guild in list(self.guilds):
            if guild.id in ALLOWED_GUILD_IDS:
                continue
            log.warning("Сервер %s (%s) не входит в список разрешённых — бот выходит", guild.name, guild.id)
            try:
                await guild.leave()
            except Exception:
                log.exception("Не удалось выйти с запрещённого сервера %s", guild.id)

    async def on_ready(self) -> None:
        log.info(
            "Бот запущен как %s (id=%s); серверов: %d",
            self.user,
            getattr(self.user, "id", "?"),
            len(self.guilds),
        )
        await self._leave_disallowed_guilds()
        if REMOTE:
            await publish_state_once()
            if not BALANCES_LOADED:
                await load_balances_remote()
            if not PROGRESS_LOADED:
                await load_progress_remote()
            if not COOLDOWNS_LOADED:
                await load_command_cooldowns_remote()
            if not BUSINESSES_LOADED:
                await load_businesses_remote()
        if not getattr(self, "_commands_synced", False):
            self._commands_synced = True
            for guild in self.guilds:
                if guild.id not in ALLOWED_GUILD_IDS:
                    continue
                try:
                    # Глобальные команды уже синхронизированы в setup_hook (лимит Discord — 100).
                    # Guild-команды (могг, билеты, бизнес) дублируем на каждый разрешённый сервер,
                    # чтобы на тестовом сервере тоже работали слэш-варианты.
                    copy_main_guild_commands_to(guild)
                    await self.tree.sync(guild=guild)
                    log.info("Гильд-команды синхронизированы для сервера %s", guild.id)
                except Exception:
                    log.exception("Не удалось синхронизировать команды для сервера %s", guild.id)
        if not getattr(self, "_notice_cleanup_done", False):
            self._notice_cleanup_done = True
            asyncio.create_task(cleanup_legacy_notice_threads())
        if PROGRESS_LOADED and not getattr(self, "_rights_reconciled", False):
            self._rights_reconciled = True
            asyncio.create_task(reconcile_purchased_rights())

    async def on_guild_join(self, guild: discord.Guild) -> None:
        if guild.id not in ALLOWED_GUILD_IDS:
            log.warning(
                "Попытка добавить бота на запрещённый сервер %s (%s) — выхожу",
                guild.name,
                guild.id,
            )
            try:
                await guild.leave()
            except Exception:
                log.exception("Не удалось выйти с запрещённого сервера %s", guild.id)
            return
        log.info("Добавлен на сервер %s (%s)", guild.name, guild.id)
        try:
            copy_main_guild_commands_to(guild)
            await self.tree.sync(guild=guild)
        except Exception:
            log.exception("Не удалось синхронизировать команды для сервера %s", guild.id)
        self.last_state_core = None
        if REMOTE:
            try:
                await publish_state_once()
            except Exception:
                log.exception("Не удалось опубликовать список серверов после добавления на %s", guild.id)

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
        try:
            if REMOTE and BUSINESSES_LOADED and BUSINESSES_DIRTY:
                await save_businesses_remote()
            elif not REMOTE and BUSINESSES_DIRTY:
                save_local_businesses()
        except Exception:
            log.exception("Не удалось сохранить бизнесы при остановке")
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
            "slash": getattr(command, "app_command", None) is not None,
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
    for guild in sorted((g for g in bot.guilds if g.id in ALLOWED_GUILD_IDS), key=lambda g: g.name.lower()):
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


@tasks.loop(seconds=300)
async def maintenance_loop() -> None:
    try:
        prune_expired_cooldowns()
        prune_quote_caches()
        gc.collect()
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


COMMAND_NAME_CHAR_RE = re.compile(r"[A-Za-zА-Яа-яЁё0-9]")

# Раскладка: если команду набрали не переключив язык, переводим буквы туда-обратно.
# Например, «!привет» на английской раскладке выглядит как «!ghbdtn», а «!кд» — как «!rl».
_KEYBOARD_EN_TO_RU_CHARS = {
    "q": "й", "w": "ц", "e": "у", "r": "к", "t": "е", "y": "н", "u": "г",
    "i": "ш", "o": "щ", "p": "з", "[": "х", "]": "ъ", "a": "ф", "s": "ы",
    "d": "в", "f": "а", "g": "п", "h": "р", "j": "о", "k": "л", "l": "д",
    ";": "ж", "'": "э", "z": "я", "x": "ч", "c": "с", "v": "м", "b": "и",
    "n": "т", "m": "ь", ",": "б", ".": "ю", "/": ".", "`": "ё",
}
_KEYBOARD_RU_TO_EN_CHARS = {ru: en for en, ru in _KEYBOARD_EN_TO_RU_CHARS.items()}
_KEYBOARD_EN_TO_RU = str.maketrans(_KEYBOARD_EN_TO_RU_CHARS)
_KEYBOARD_RU_TO_EN = str.maketrans(_KEYBOARD_RU_TO_EN_CHARS)
_LAYOUT_COMMAND_RE = re.compile(r"^(\s*)([!/])([ \t]*)(\S+)(.*)$", re.DOTALL)


def layout_word_variants(word: str) -> list[str]:
    """Возвращает исходное слово и его варианты в другой раскладке."""
    key = word.casefold()
    variants = [key]
    for translated in (key.translate(_KEYBOARD_EN_TO_RU), key.translate(_KEYBOARD_RU_TO_EN)):
        if translated not in variants:
            variants.append(translated)
    return variants


def _find_command_with_layout(command_map: Any, word: str) -> tuple[Any | None, bool]:
    key = word.casefold()
    command = command_map.get(key)
    if command is not None:
        return command, False
    for variant in layout_word_variants(key)[1:]:
        command = command_map.get(variant)
        if command is not None:
            return command, True
    return None, False


def normalize_command_layout(content: str) -> str:
    """Приводит команду с неверной раскладкой к нормальному виду.

    Поддерживаются верхнеуровневые команды, алиасы, подкоманды групп
    (например, «!биз топ» → «!,bp njgs») и составная «!билет открыть».
    Аргументы после команды не изменяются.
    """
    text = content or ""
    match = _LAYOUT_COMMAND_RE.match(text)
    if match is None:
        return text
    lead, prefix, gap, first, tail = match.groups()
    if prefix not in UNKNOWN_COMMAND_PREFIXES:
        return text
    command_map = getattr(bot, "all_commands", None)
    if not command_map:
        return text
    command, changed = _find_command_with_layout(command_map, first)
    if command is None:
        return text
    parts = [command.name]
    remaining = tail
    current = command
    while hasattr(current, "all_commands"):
        sub_match = re.match(r"^([ \t]+)(\S+)(.*)$", remaining, flags=re.DOTALL)
        if sub_match is None:
            break
        separator, token, after = sub_match.groups()
        subcommand, sub_changed = _find_command_with_layout(current.all_commands, token)
        if subcommand is None:
            break
        parts.append(subcommand.name)
        if sub_changed:
            changed = True
        current = subcommand
        remaining = after
    if current.name in ("билет", "билеты") and not hasattr(current, "all_commands"):
        extra_match = re.match(r"^([ \t]+)(\S+)(.*)$", remaining, flags=re.DOTALL)
        if extra_match is not None:
            _separator, token, after = extra_match.groups()
            if token.casefold() != "открыть" and "открыть" in layout_word_variants(token):
                parts.append("открыть")
                changed = True
                remaining = after
    if not changed:
        return text
    return f"{lead}{prefix}{gap}{' '.join(parts)}{remaining}"


def _clone_message_with_content(message: Any, content: str) -> Any:
    if getattr(message, "content", None) == content:
        return message
    clone = copy.copy(message)
    clone.content = content
    return clone


async def get_command_context(message: Any, normalized_content: str) -> commands.Context:
    """Создаёт контекст команды с учётом раскладки; для текстового «/» использует префикс «!»."""
    content = normalized_content
    if content.startswith("/"):
        content = f"{bot.command_prefix}{content[1:]}"
    origin = _clone_message_with_content(message, content)
    return await bot.get_context(origin)


def parse_command_token(content: str) -> tuple[str, str] | None:
    """Возвращает (префикс, имя_команды) или None."""
    text = (content or "").strip()
    if not text or text[0] not in UNKNOWN_COMMAND_PREFIXES:
        return None
    prefix = text[0]
    rest = text[1:].lstrip()
    if not rest:
        return None
    name = rest.split(None, 1)[0]
    if not COMMAND_NAME_CHAR_RE.search(name):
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


def is_main_chat(channel: Any) -> bool:
    """True для основного чата сервера (не для веток, в т.ч. приватных уведомлений)."""
    if channel is None:
        return False
    if isinstance(channel, discord.Thread) or getattr(channel, "parent_id", None) is not None:
        return False
    if getattr(channel, "id", None) == MAIN_CHAT_ID:
        return True
    guild = getattr(channel, "guild", None)
    if guild is not None and getattr(guild, "id", None) != MAIN_CHAT_GUILD_ID:
        # На других (тестовых) серверах команды в «основном» канале не удаляем:
        # правило про основной чат действует только на основном сервере.
        return False
    return "основной" in (getattr(channel, "name", "") or "").casefold()


def commands_channel_mention(guild: Any) -> str:
    for ch in getattr(guild, "text_channels", None) or []:
        if "команды" in (getattr(ch, "name", "") or "").casefold():
            cid = getattr(ch, "id", None)
            if cid is not None:
                return f"<#{cid}>"
    return f"<#{COMMANDS_CHANNEL_ID}>"


def main_chat_command_reply(guild: Any) -> str:
    return MAIN_CHAT_COMMAND_REPLY_TEMPLATE.format(channel=commands_channel_mention(guild))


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
    if message.guild.id not in ALLOWED_GUILD_IDS:
        return

    content = message.content or ""
    stripped = content.strip()
    if not stripped and not message.attachments:
        return
    effective_content = normalize_command_layout(content)
    parsed = parse_command_token(effective_content) if effective_content[:1] in UNKNOWN_COMMAND_PREFIXES else None
    guild_cfg = guild_config(message.guild.id)
    ticket_open = is_ticket_open_text(effective_content)
    # Основной чат: сообщения-команды на «!» и «/» удаляем и пишем автору приватно
    # (в ветке «Уведомление», её видит только автор), куда идти за командами.
    if content[:1] in UNKNOWN_COMMAND_PREFIXES and is_main_chat(message.channel):
        await delete_blocked_command_message(message)
        try:
            await notify_author(message, main_chat_command_reply(message.guild))
        except Exception:
            log.exception("Не удалось отправить уведомление автору команды в основном чате")
        return
    # Автоудаление команд в канале: любые сообщения на «!» и «/» удаляем, не отвечаем
    if content[:1] in UNKNOWN_COMMAND_PREFIXES and delete_commands_for_channel(guild_cfg, message.channel):
        await delete_blocked_command_message(message)
        return
    # Заблокированная в этом канале команда: удаляем сообщение и не отвечаем
    blocked_name = TICKET_OPEN_COMMAND_NAME if ticket_open else (parsed[1].casefold() if parsed is not None else None)
    if blocked_name and command_blocked_for_channel(guild_cfg, message.channel, blocked_name):
        await delete_blocked_command_message(message)
        return
    # «!билет открыть» / «!билеты открыть» — отдельная команда «билет-открыть»
    if ticket_open:
        ctx = await get_command_context(message, effective_content)
        if await check_named_cooldown(ctx, TICKET_OPEN_COMMAND_NAME):
            await say_open_ticket(ctx)
        return

    if effective_content.startswith(bot.command_prefix):
        ctx = await get_command_context(message, effective_content)
        if ctx.valid:
            await bot.invoke(ctx)
            return
        reply_text = build_unknown_command_reply(content, parsed)
        if reply_text:
            await message.reply(reply_text, allowed_mentions=discord.AllowedMentions.none())
            return
    elif effective_content.startswith("/"):
        if effective_content != content and parsed is not None and parsed[1].casefold() in known_command_names():
            ctx = await get_command_context(message, effective_content)
            if ctx.valid:
                await bot.invoke(ctx)
                return
        reply_text = build_unknown_command_reply(content, parsed)
        if reply_text:
            await message.reply(reply_text, allowed_mentions=discord.AllowedMentions.none())
            return

    rules = rules_for_channel(guild_cfg, message.channel)
    if any(rules.values()):
        reasons = moderation_reasons(message, rules)
        if reasons:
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
            return

    await maybe_chat_reply(message)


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


async def notify_author(message: discord.Message, text: str = FORBIDDEN_REPLY) -> None:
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
                    await thread.send(text)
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
            text,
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


async def check_named_cooldown(ctx: commands.Context, name: str) -> bool:
    """Проверка и выставление кулдауна по явному имени команды (для составных команд вроде «билет-открыть»)."""
    guild = getattr(ctx, "guild", None)
    user = getattr(ctx, "author", None)
    if guild is None or user is None:
        return True
    if getattr(user, "bot", False):
        return True
    try:
        cfg = guild_config(guild.id)
        seconds = cooldown_get(cfg, name)
        if seconds <= 0 and " " in name:
            # Подкоманды гибридных групп (например «бизнес инфо») используют кулдаун группы,
            # настроенный на сайте для «бизнес».
            seconds = cooldown_get(cfg, name.split(" ", 1)[0])
    except Exception:
        log.exception("Не удалось прочитать кулдаун команды %s", name)
        return True
    if seconds <= 0:
        return True
    now = time.time()
    left = cooldown_remaining(guild, user.id, name, now)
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
    COMMAND_COOLDOWNS[command_cooldown_key(guild, user.id, name)] = now + seconds
    mark_cooldowns_dirty()
    return True


async def check_command_cooldown(ctx: commands.Context) -> bool:
    command = getattr(ctx, "command", None)
    if command is None:
        return True
    return await check_named_cooldown(ctx, command.qualified_name)


if not REMOTE:
    load_local_command_cooldowns()

bot.add_check(check_command_cooldown, call_once=True)


async def check_blocked_interaction(interaction: discord.Interaction) -> bool:
    """Слэш-команды в заблокированном для канала списке молча не выполняются."""
    guild = getattr(interaction, "guild", None)
    channel = getattr(interaction, "channel", None)
    if guild is None or channel is None:
        return True
    if guild.id not in ALLOWED_GUILD_IDS:
        return False
    cmd = getattr(interaction, "command", None)
    name = getattr(cmd, "qualified_name", None) or getattr(cmd, "name", None)
    if not name:
        return True
    # Основной чат: любую слэш-команду не выполняем и показываем автору эфемерную
    # подсказку (её видит только он), куда идти за командами.
    if is_main_chat(channel):
        log.info(
            "Слэш-команда /%s в основном чате (сервер %s) — не выполняю, показываю подсказку",
            name,
            guild.id,
        )
        try:
            await interaction.response.send_message(main_chat_command_reply(guild), ephemeral=True)
        except discord.HTTPException:
            log.exception("Не удалось отправить эфемерную подсказку в основном чате")
        return False
    try:
        cfg = guild_config(guild.id)
        blocked = blocked_commands_for_channel(cfg, channel)
        delete_all = delete_commands_for_channel(cfg, channel)
    except Exception:
        return True
    if delete_all or name.casefold() in blocked:
        log.info(
            "Команда /%s %s в канале %s (сервер %s) — не отвечаю",
            name,
            "удаляется (автоудаление команд)" if delete_all else "заблокирована",
            getattr(channel, "id", "?"),
            guild.id,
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


def pick_prediction(guild_id: int | None = None) -> str:
    chance = PREDICTION_BAD_CHANCE if guild_id is None else chance_get(guild_id, "prediction_bad") / 100.0
    pool = PREDICTIONS_BAD if random.random() < chance else PREDICTIONS_GOOD
    return random.choice(pool)


async def say_prediction(ctx: commands.Context) -> None:
    await ctx.reply(pick_prediction(ctx.guild.id if ctx.guild else None), embed=image_embed("predskazanie"), allowed_mentions=discord.AllowedMentions.none())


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


def active_user_cooldowns(guild_id: int, user_id: int, now: float | None = None) -> list[tuple[str, float]]:
    """Активные кулдауны участника на сервере: [(имя команды, осталось секунд)]."""
    current = time.time() if now is None else float(now)
    rows: list[tuple[str, float]] = []
    removed = False
    for (gid, uid, name), deadline in list(COMMAND_COOLDOWNS.items()):
        if gid != int(guild_id) or uid != int(user_id):
            continue
        left = deadline - current
        if left <= 0:
            COMMAND_COOLDOWNS.pop((gid, uid, name), None)
            removed = True
            continue
        rows.append((name, left))
    if removed:
        mark_cooldowns_dirty()
    rows.sort(key=lambda item: (item[1], item[0]))
    return rows


async def say_cooldowns(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    rows = active_user_cooldowns(ctx.guild.id, ctx.author.id)
    embed = discord.Embed(title="⏳ Активные кулдауны", color=discord.Color.orange())
    if not rows:
        embed.description = "Все команды доступны — активных кулдаунов нет."
    else:
        lines = [f"Всего активных: **{len(rows)}**", ""]
        for name, left in rows:
            lines.append(f"• `!{name}` — **{format_cooldown_left(left)}**")
        embed.description = "\n".join(lines)
        embed.set_footer(text="Кулдауны считаются для тебя на этом сервере.")
    await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="кулдаун", description="Показать твои активные кулдауны и сколько осталось")
@app_commands.guilds(MAIN_GUILD)
async def cooldown_cmd(ctx: commands.Context) -> None:
    await say_cooldowns(ctx)


@bot.hybrid_command(name="кд", description="Показать твои активные кулдауны и сколько осталось")
@app_commands.guilds(MAIN_GUILD)
async def kd_cmd(ctx: commands.Context) -> None:
    await say_cooldowns(ctx)


@bot.hybrid_command(name="кулдауны", description="Показать твои активные кулдауны и сколько осталось")
@app_commands.guilds(MAIN_GUILD)
async def cooldowns_cmd(ctx: commands.Context) -> None:
    await say_cooldowns(ctx)


HELP_COMMANDS: tuple[tuple[str, str, str, str], ...] = (
    # (команда, вариации, эмодзи, краткое описание)
    ("привет", "", "👋", "поздороваться"),
    ("кто", "", "🎯", "случайный участник"),
    ("я", "", "💯", "случайный процент"),
    ("цитата", "", "📜", "случайная цитата"),
    ("предсказание", "", "🔮", "случайное предсказание"),
    ("рандом", "", "🎲", "да или нет"),
    ("вероятность", "", "📊", "вероятность фразы"),
    ("могг", "мог, моггнуть, могнуть, mogg, mog", "💪", "моггнуть участника — шанс 50 на 50"),
    ("баланс", "бал", "🐵", "баланс обезьянок"),
    ("кредит", "", "🎁", "получить 10–100 обезьянок"),
    ("работа", "работать", "💼", "заработать обезьянок — зарплата растёт с уровнем работы"),
    ("казино", "каз, деп", "🎰", "ставка: удвоить или проиграть"),
    ("балтоп", "баланстоп", "🏆", "топ-5 по обезьянкам"),
    ("кража", "украсть", "🥷", "украсть обезьянок у участника"),
    ("дуэль", "", "⚔️", "вызвать участника на дуэль (со ставкой или без)"),
    ("ограбление", "граба", "🦹", "ограбить банк: 2500–10000 или штраф до 15 000"),
    ("перевести", "перевод, сбп, перекинуть", "💸", "перевести обезьянок (комиссия 10%)"),
    ("банк", "", "🏦", "банк: пополнить или снять электронных обезьянок"),
    ("бизнес", "", "🏢", "бизнес (алиас `!биз`): инфо, купить, собрать доход, топ (до 10 000 обезьянок/час)"),
    ("топбизнес", "топбиз, топбизнесы, топбизы", "🏆", "топ бизнесов по деньгам в кассе (также `!биз топ` и `/бизнес топ`)"),
    ("бравлстарс", "бравл, бс", "🎮", "сыграть 1–5 каток в Бравл Старс (в среднем +8 кубков за катку)"),
    ("бстопы", "бстоп, бравлтоп, бравлтопы, бравлстарстопы, бравлстарстоп", "🏆", "топ игроков Бравл Старс по кубкам"),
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
    ("создатель", "автор", "🛠️", "кто создал бота"),
    ("поесть", "есть, еда, покушать, кушать", "🍽️", "поесть и набрать вес (от 10 г до 5 кг)"),
    ("вес", "", "⚖️", "узнать свой вес или вес участника"),
    ("топвес", "топжирных, топжир, топеда", "⚖️", "топ-5 самых толстых"),
    ("квиз", "опрос", "❓", "квиз с 4 вариантами ответа — победителю 100–300 обезьянок"),
    ("собрать", "", "🗑️", "собрать мусор (выбор: мусор)"),
    ("мусор", "", "🗑️", "показать мусор и продать его"),
    ("билет", "билеты", "🎟️", "сколько у тебя лотерейных билетов"),
    ("билет-открыть", "", "🎟️", "открыть лотерейный билет (3 кнопки, приз до 5 000 обезьянок)"),
    ("магазин", "шоп, магаз", "🛒", "магазин: ловуны, бусты, права и прочее (билеты, Бабл ти)"),
    ("кулдаун", "кд, кулдауны", "⏳", "список твоих активных кулдаунов и сколько осталось"),
    ("ловун", "", "🐾", "ловуны: доход, улучшение и сбор обезьянок"),
    ("бусты", "", "⭐", "твои активные бусты и их статы"),
    ("команды", "", "📖", "список команд"),
)


# Категории справки: (название, подзаголовок, команды). Одна категория — одна страница.
HELP_PAGES: tuple[tuple[str, str, tuple[str, ...]], ...] = (
    ("👋 Знакомства и развлечения",
     "Поздороваться, испытать удачу и проверить IQ.",
     ("привет", "кто", "я", "цитата", "предсказание", "рандом", "вероятность", "могг", "iq")),
    ("🐵 Валюта — обезьянки",
     "Баланс, заработок, переводы и банк.",
      ("баланс", "кредит", "работа", "балтоп", "перевести", "банк", "бизнес", "топбизнес")),
    ("🏆 Бравл Старс",
     "1–5 каток подряд: за каждую либо плюс, либо слив кубков (в среднем +8 за катку).",
     ("бравлстарс", "бстопы")),
    ("🥷 Криминал, дуэль и казино",
     "Кража, ограбление банка, дуэль и казино. Осторожнее с полицией!",
     ("кража", "ограбление", "дуэль", "казино")),
    ("🗑️ Мусор и 🎟️ билеты",
     "Собирай мусор и сдавай его на обезьянок: 100 г = 10 обезьянок. С шансом 40% в мусоре найдётся лотерейный билет!",
     ("собрать", "мусор", "билет", "билет-открыть")),
    ("🛒 Магазин, ловуны, бусты, права и прочее",
     "Ловуны приносят обезьянок каждый час, бусты усиливают тебя, права дают личные привилегии, а в «Прочем» — лотерейные билеты и Бабл ти.",
     ("магазин", "ловун", "бусты")),
    ("💩 Какашки и 💦 дрочка",
     "Большие дела и громкие результаты.",
     ("какать", "топкакунов", "дрочить", "топдрочунов")),
    ("💛 Моча и 💨 рыги с пуками",
     "Жёлтый прогресс и самые громкие приколы.",
     ("поссать", "топсыкунов", "рыгнуть", "топрыгачей", "пук", "топпердунов")),
    ("🍽️ Еда и вес",
     "Ешь, набирай вес и лезь в топ самых толстых.",
     ("поесть", "вес", "топвес")),
    ("🎯 Квиз и создатель",
     "Проверь эрудицию и узнай, кто создал бота.",
     ("квиз", "создатель")),
    ("⏳ Кулдауны",
     "Показывает все твои активные кулдауны и время до конца.",
     ("кулдаун",)),
    ("🔞 18+ и прочее",
     "Взрослое, грубое и сама справка.",
     ("67", "порно", "команды")),
)


def _help_command_block(row: tuple[str, str, str, str]) -> str:
    """Команда отдельным блоком кода — в Discord его можно скопировать нажатием."""
    name, aliases, emoji, description = row
    desc = description[:1].upper() + description[1:] if description else ""
    alias_list = [a.strip() for a in str(aliases or "").split(",") if a.strip()]
    extra = []
    if alias_list:
        extra.append("алиасы: " + ", ".join(f"`!{a}`" for a in alias_list))
    extra.append(f"слэш: `/{name}`")
    return "\n".join((
        f"### {emoji} {desc}",
        f"```!{name}```",
        "-# " + " · ".join(extra),
    ))


def help_command_line(row: tuple[str, str, str, str]) -> str:
    """Строка для копирования: «!команда (алиасы) — описание»."""
    name, aliases, emoji, description = row
    alias_list = [a.strip() for a in str(aliases or "").split(",") if a.strip()]
    alias_text = f" ({', '.join('!' + a for a in alias_list)})" if alias_list else ""
    return f"!{name}{alias_text} — {description}"


def help_pages() -> list[tuple[str, str, list[tuple[str, str, str, str]]]]:
    global _HELP_PAGES_CACHE
    if _HELP_PAGES_CACHE is not None:
        return _HELP_PAGES_CACHE
    rows_by_name = {row[0]: row for row in HELP_COMMANDS}
    used: set[str] = set()
    pages: list[tuple[str, str, list[tuple[str, str, str, str]]]] = []
    for title, subtitle, names in HELP_PAGES:
        rows = []
        for n in names:
            row = rows_by_name.get(n)
            if row is not None and n not in used:
                rows.append(row)
                used.add(n)
        if rows:
            pages.append((title, subtitle, rows))
    rest = [row for row in HELP_COMMANDS if row[0] not in used]
    if rest:
        if pages:
            title, subtitle, rows = pages[-1]
            pages[-1] = (title, subtitle, rows + rest)
        else:
            pages.append(("📖 Команды", "Все команды бота.", rest))
    _HELP_PAGES_CACHE = pages
    return pages


def build_help_text() -> str:
    lines = ['Команды также работают через "/"; регистр не важен (!БАЛ = !бал).', ""]
    for row in HELP_COMMANDS:
        lines.append(help_command_line(row))
    return "\n".join(lines)


def build_help_embed(page: int = 0) -> discord.Embed:
    pages = help_pages()
    total = len(pages)
    index = max(0, min(total - 1, int(page)))
    title, subtitle, rows = pages[index]
    blocks = [_help_command_block(row) for row in rows]
    description = f"## {title}\n{subtitle}\n\n" + "\n\n".join(blocks)
    embed = discord.Embed(
        title="📖 Команды бота",
        description=description,
        color=discord.Color.blurple(),
    )
    embed.set_footer(
        text=(
            f"Страница {index + 1} из {total} · нажми на блок кода — команда скопируется · "
            "все команды работают и через /"
        )
    )
    attach_image(embed, "komandy")
    return embed


class HelpPagesView(discord.ui.View):
    def __init__(self, author_id: int | None = None, page: int = 0) -> None:
        super().__init__(timeout=900)
        self.author_id = author_id
        self.page = page
        self.prev_button = discord.ui.Button(label="⬅ Назад", style=discord.ButtonStyle.secondary, row=0)
        self.page_button = discord.ui.Button(label="", style=discord.ButtonStyle.primary, disabled=True, row=0)
        self.next_button = discord.ui.Button(label="Вперёд ➡", style=discord.ButtonStyle.secondary, row=0)
        self.prev_button.callback = self.on_prev
        self.next_button.callback = self.on_next
        self.copy_button = discord.ui.Button(
            label="📋 Скопировать команды страницы",
            style=discord.ButtonStyle.success,
            row=2,
        )
        self.copy_button.callback = self.on_copy
        self.category_select = discord.ui.Select(
            placeholder="🗂 Перейти к категории…",
            row=1,
            options=self._select_options(),
        )
        self.category_select.callback = self.on_select
        for item in (self.prev_button, self.page_button, self.next_button, self.category_select, self.copy_button):
            self.add_item(item)
        self.sync()

    def _select_options(self) -> list[discord.SelectOption]:
        pages = help_pages()
        return [
            discord.SelectOption(label=title[:100], value=str(i), default=(i == self.page))
            for i, (title, _subtitle, _rows) in enumerate(pages)
        ]

    def sync(self) -> None:
        total = len(help_pages())
        self.page = max(0, min(total - 1, self.page))
        self.prev_button.disabled = self.page <= 0
        self.next_button.disabled = self.page >= total - 1
        self.page_button.label = f"Страница {self.page + 1} / {total}"
        for option in self.category_select.options:
            option.default = option.value == str(self.page)

    async def _check_author(self, interaction: discord.Interaction) -> bool:
        if self.author_id is not None and interaction.user.id != self.author_id:
            try:
                await interaction.response.send_message("Эту справку листает тот, кто её вызвал 🙂", ephemeral=True)
            except discord.HTTPException:
                pass
            return False
        return True

    async def _show_page(self, interaction: discord.Interaction, page: int) -> None:
        self.page = page
        self.sync()
        await interaction.response.edit_message(embed=build_help_embed(self.page), view=self)

    async def on_prev(self, interaction: discord.Interaction) -> None:
        if not await self._check_author(interaction):
            return
        await self._show_page(interaction, self.page - 1)

    async def on_next(self, interaction: discord.Interaction) -> None:
        if not await self._check_author(interaction):
            return
        await self._show_page(interaction, self.page + 1)

    async def on_select(self, interaction: discord.Interaction) -> None:
        if not await self._check_author(interaction):
            return
        try:
            page = int(self.category_select.values[0])
        except (ValueError, IndexError):
            return
        await self._show_page(interaction, page)

    async def on_copy(self, interaction: discord.Interaction) -> None:
        if not await self._check_author(interaction):
            return
        pages = help_pages()
        title, _subtitle, rows = pages[self.page]
        lines = [help_command_line(row) for row in rows]
        text = f"📋 Команды: {title}\n" + "```\n" + "\n".join(lines) + "\n```"
        if len(text) > 1990:
            text = text[:1980] + "…\n```"
        try:
            await interaction.response.send_message(text, ephemeral=True, allowed_mentions=discord.AllowedMentions.none())
        except discord.HTTPException:
            pass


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
    if random.random() < chance_get(ctx.guild.id, "casino_police") / 100.0:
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
    casino_chance = min(0.99, chance_get(ctx.guild.id, "casino_win") / 100.0 + boost_bonus_for(ctx.guild.id, ctx.author.id, "casino"))
    win = random.random() < casino_chance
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


def work_level_of(entry: dict[str, Any]) -> int:
    return max(1, min(WORK_LEVEL_MAX, _to_int(entry.get("work_level")) or 1))


def work_multiplier(level: int) -> int:
    return int(WORK_LEVEL_MULT.get(max(1, min(WORK_LEVEL_MAX, int(level))), 1))


def work_quota_max(level: int) -> int:
    return int(WORK_LEVEL_QUOTA.get(max(1, min(WORK_LEVEL_MAX, int(level))), WORK_LEVEL_QUOTA[WORK_LEVEL_MAX]))


async def say_work(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    entry = progress_get(ctx.guild.id, ctx.author.id)
    level = work_level_of(entry)
    mult = work_multiplier(level)
    quota_max = work_quota_max(level)
    earned = random.randint(WORK_MIN, WORK_MAX) * mult
    line = random.choice(WORK_MESSAGES).format(n=random.randint(1, 25), m=format_monkeys(earned))
    quota = int(entry.get("work_quota", 0) or 0) + 1
    if quota >= quota_max:
        bonus = random.randint(WORK_BONUS_MIN, WORK_BONUS_MAX)
        new_level = min(WORK_LEVEL_MAX, level + 1)
        total = balance_add(ctx.guild.id, ctx.author.id, earned + bonus)
        progress_set(ctx.guild.id, ctx.author.id, "work_level", new_level)
        progress_set(ctx.guild.id, ctx.author.id, "work_quota", 0)
        if new_level > level:
            new_mult = work_multiplier(new_level)
            level_line = (
                f"⬆️ Уровень работы повышен: **{level} → {new_level}** — "
                f"выплата за смену теперь **×{new_mult}**!"
            )
            next_max = work_quota_max(new_level)
        else:
            level_line = f"🏆 Уровень работы: **{WORK_LEVEL_MAX}** (максимум) — выплата **×{mult}**"
            next_max = quota_max
        text = (
            f"{line}\n"
            f"🎉 Премия за {quota_max} смен! Тебе начислено ещё **{format_monkeys(bonus)}**\n"
            f"{level_line}\n"
            f"🐵 Баланс: **{format_monkeys(total)}**\n"
            f"📈 До премии (0)/{next_max}"
        )
    else:
        total = balance_add(ctx.guild.id, ctx.author.id, earned)
        progress_set(ctx.guild.id, ctx.author.id, "work_quota", quota)
        text = (
            f"{line}\n"
            f"🐵 Баланс: **{format_monkeys(total)}**\n"
            f"💼 Уровень работы: {level} (выплата ×{mult})\n"
            f"📈 До премии ({quota})/{quota_max}"
        )
    await ctx.reply(text, embed=image_embed("rabota"), allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="работа", description="Заработать обезьянок — зарплата растёт с уровнем работы")
async def rabota(ctx: commands.Context) -> None:
    await say_work(ctx)


@bot.hybrid_command(name="работать", description="Заработать обезьянок — зарплата растёт с уровнем работы")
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


# ===================== СОЗДАТЕЛЬ =====================

CREATOR_REPLIES: tuple[str, ...] = (
    "🛠️ Меня создал — **медузойд**! Он написал весь мой код и поселил сюда обезьянок 🐵",
    "👨‍💻 Автор этого бота — **медузойд**. Передай ему привет и спасибо за все приколы!",
    "⚡ Меня создал — **медузойд**. Без него я был бы просто файлом на диске.",
)


async def say_creator(ctx: commands.Context) -> None:
    await ctx.reply(
        random.choice(CREATOR_REPLIES),
        embed=image_embed("sozdatel"),
        allowed_mentions=discord.AllowedMentions.none(),
    )


@bot.hybrid_command(name="создатель", description="Кто создал бота")
async def sozdatel_cmd(ctx: commands.Context) -> None:
    await say_creator(ctx)


@bot.hybrid_command(name="автор", description="Кто создал бота")
async def avtor_cmd(ctx: commands.Context) -> None:
    await say_creator(ctx)


# ===================== ЕДА, ВЕС И ТОП ТОЛСТЯКОВ =====================

EAT_MIN_GRAMS = 10
EAT_MAX_GRAMS = 5000
EAT_SMALL_MAX = 300
EAT_MEDIUM_MAX = 1000
EAT_BIG_MAX = 2500

EAT_SMALL_PHRASES: tuple[str, ...] = (
    "🍽️ Поел как сопляк: всего {mass} — даже кот больше ест!",
    "🍽️ {mass} — это не еда, а так, сопляк поклевал!",
    "🍽️ Покушал на {mass} — ветром сдует, честное слово!",
    "🍽️ Соплячная порция: {mass} — желудок даже не заметил.",
    "🍽️ Ты схавал {mass} и сидишь довольный, как будто слона съел!",
    "🍽️ Всего {mass} — таракану и то больше перепадает.",
    "🍽️ {mass} — ну ты и обжора... шутка, сопляк!",
    "🍽️ Микро-перекус на {mass} — наелся, называется!",
)

EAT_MEDIUM_PHRASES: tuple[str, ...] = (
    "🍽️ Нормально перекусил: {mass} — уже не сопляк!",
    "🍽️ Схавал {mass} — голод притих, но не ушёл.",
    "🍽️ {mass} в тебе — неплохой обед!",
    "🍽️ Подкрепился на {mass} — можно жить!",
    "🍽️ {mass} — уже похоже на человека!",
    "🍽️ Умял {mass} и не поперхнулся!",
    "🍽️ Не богатырская, но честная порция: {mass}.",
    "🍽️ {mass} — сытнее, чем вчера, но до шведского стола далеко.",
)

EAT_BIG_PHRASES: tuple[str, ...] = (
    "🍽️ Плотно поел: {mass} — живот набит под завязку!",
    "🍽️ Ты умял {mass} — тарелка просила пощады!",
    "🍽️ Серьёзный обед на {mass} — молодец, не сопляк!",
    "🍽️ {mass} ушли внутрь — теперь ты тяжелее на целых {mass}!",
    "🍽️ От пуза наелся: {mass} — штаны уже не те!",
    "🍽️ {mass} — вот это по-нашему!",
    "🍽️ Хорошая порция: {mass} — второе тоже влезло!",
    "🍽️ Съел {mass} — доволен, как удав!",
)

EAT_FEAST_PHRASES: tuple[str, ...] = (
    "🍽️ Шведский стол! Ты умял {mass} — стол опустел, повара в шоке!",
    "🍽️ {mass} за один присест — это уже шведский стол!",
    "🍽️ Ты снёс {mass} еды — живот трещит по швам!",
    "🍽️ Пирушка века: {mass} ушли в тебя за милую душу!",
    "🍽️ {mass} — да ты не ешь, а обедаешь как на шведском столе!",
    "🍽️ Налетел на {mass} — теперь тебя с места не сдвинуть!",
    "🍽️ Целый шведский стол на {mass} — молодец, настоящий обжора!",
    "🍽️ {mass} съедено — от тарелок остались только воспоминания!",
)


def eat_phrase(grams: int) -> str:
    grams = int(grams)
    if grams <= EAT_SMALL_MAX:
        pool = EAT_SMALL_PHRASES
    elif grams <= EAT_MEDIUM_MAX:
        pool = EAT_MEDIUM_PHRASES
    elif grams <= EAT_BIG_MAX:
        pool = EAT_BIG_PHRASES
    else:
        pool = EAT_FEAST_PHRASES
    return random.choice(pool).format(mass=format_mass(grams))


async def say_eat(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    grams = random.randint(EAT_MIN_GRAMS, EAT_MAX_GRAMS)
    total = progress_add(ctx.guild.id, ctx.author.id, "weight", grams)
    text = (
        f"{eat_phrase(grams)}\n"
        f"⚖️ Твой вес теперь: **{format_mass(total)}**"
    )
    await ctx.reply(text, embed=image_embed("eda"), allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="поесть", description="Поесть и набрать вес (от 10 г до 5 кг)")
async def poest_cmd(ctx: commands.Context) -> None:
    await say_eat(ctx)


@bot.hybrid_command(name="есть", description="Поесть и набрать вес (от 10 г до 5 кг)")
async def est_cmd(ctx: commands.Context) -> None:
    await say_eat(ctx)


@bot.hybrid_command(name="еда", description="Поесть и набрать вес (от 10 г до 5 кг)")
async def eda_cmd(ctx: commands.Context) -> None:
    await say_eat(ctx)


@bot.hybrid_command(name="покушать", description="Поесть и набрать вес (от 10 г до 5 кг)")
async def pokushat_cmd(ctx: commands.Context) -> None:
    await say_eat(ctx)


@bot.hybrid_command(name="кушать", description="Поесть и набрать вес (от 10 г до 5 кг)")
async def kushat_cmd(ctx: commands.Context) -> None:
    await say_eat(ctx)


async def say_weight(ctx: commands.Context, target_raw: str = "") -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    if not str(target_raw).strip():
        grams = weight_get(ctx.guild.id, ctx.author.id)
        if grams <= 0:
            text = "⚖️ Твой вес: **0 г** — ты ещё ничего не ел! Напиши `!поесть`."
        else:
            text = f"⚖️ Твой вес: **{format_mass(grams)}**"
        await ctx.reply(text, embed=image_embed("ves"), allowed_mentions=discord.AllowedMentions.none())
        return
    query = normalize_member_query(target_raw)
    if not query:
        await ctx.reply(
            "⚖️ Напиши ник участника: `!вес @ник` или `!вес Ник`",
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    member = resolve_member_by_query(ctx.guild, target_raw)
    if member is None:
        await ctx.reply(
            f"⚖️ Не нашёл участника «{query[:100]}» на сервере.",
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    name = discord.utils.escape_markdown(getattr(member, "display_name", None) or member.name)
    if member.bot:
        await ctx.reply(
            f"🤖 У ботов нет веса — **{name}** не в игре!",
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    grams = weight_get(ctx.guild.id, member.id)
    if grams <= 0:
        text = f"⚖️ Вес **{name}**: **0 г** — ещё ничего не ел!"
    else:
        text = f"⚖️ Вес **{name}**: **{format_mass(grams)}**"
    await ctx.reply(text, embed=image_embed("ves"), allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="вес", description="Узнать свой вес или вес участника")
@app_commands.describe(target="Ник или @упоминание участника (необязательно)")
async def ves_cmd(ctx: commands.Context, *, target: str = "") -> None:
    await say_weight(ctx, target)


def build_weighttop_embed(guild: discord.Guild | None, rows: list[tuple[int, int]]) -> discord.Embed:
    embed = discord.Embed(
        title="⚖️ Топ-5 — самые толстые",
        color=discord.Color.from_rgb(184, 115, 51),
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
    embed.set_footer(text=f"Всего едоков: {len(weight_top(guild.id, 100000)) if guild else 0}")
    attach_image(embed, "topves")
    return embed


async def say_weight_top(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    rows = weight_top(ctx.guild.id, 5)
    embed = build_weighttop_embed(ctx.guild, rows)
    if not rows:
        embed.description = "Пока никто ничего не съел — начни с `!поесть`!"
    await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="топвес", description="Топ-5 самых толстых участников")
async def topves_cmd(ctx: commands.Context) -> None:
    await say_weight_top(ctx)


@bot.hybrid_command(name="топжирных", description="Топ-5 самых толстых участников")
async def topzhirnyh_cmd(ctx: commands.Context) -> None:
    await say_weight_top(ctx)


@bot.hybrid_command(name="топжир", description="Топ-5 самых толстых участников")
async def topzhir_cmd(ctx: commands.Context) -> None:
    await say_weight_top(ctx)


@bot.hybrid_command(name="топеда", description="Топ-5 самых толстых участников")
async def topeda_cmd(ctx: commands.Context) -> None:
    await say_weight_top(ctx)


# ===================== КВИЗ =====================

QUIZ_MIN_REWARD = 100
QUIZ_MAX_REWARD = 300
QUIZ_TIMEOUT_SECONDS = 30
QUIZ_ACTIVE: dict[int, "QuizView"] = {}

QUIZ_QUESTIONS: tuple[tuple[str, str, str, str, str], ...] = (
    # --- Математика ---
    ("Сколько будет 2 + 2?", "4", "3", "5", "6"),
    ("Сколько будет 7 × 8?", "56", "54", "64", "48"),
    ("Сколько будет 9 × 9?", "81", "72", "90", "99"),
    ("Сколько будет 100 − 37?", "63", "67", "73", "57"),
    ("Сколько будет 15 + 27?", "42", "41", "43", "32"),
    ("Сколько будет 12 × 12?", "144", "124", "132", "148"),
    ("Сколько будет 144 ÷ 12?", "12", "11", "14", "16"),
    ("Сколько будет 25 × 4?", "100", "90", "110", "95"),
    ("Сколько градусов в прямом угле?", "90", "45", "180", "60"),
    ("Сколько градусов в развёрнутом угле?", "180", "90", "270", "360"),
    ("Чему равно число Пи примерно?", "3,14", "2,71", "1,61", "4,13"),
    ("Сколько сторон у шестиугольника?", "6", "5", "7", "8"),
    ("Сколько сторон у треугольника?", "3", "4", "2", "5"),
    ("Как называется результат сложения?", "Сумма", "Разность", "Произведение", "Частное"),
    ("Как называется результат умножения?", "Произведение", "Сумма", "Разность", "Частное"),
    ("Как называется результат деления?", "Частное", "Сумма", "Разность", "Произведение"),
    ("Сколько миллиметров в одном сантиметре?", "10", "100", "1000", "60"),
    ("Сколько сантиметров в одном метре?", "100", "10", "1000", "60"),
    ("Сколько метров в одном километре?", "1000", "100", "10000", "500"),
    ("Сколько граммов в одном килограмме?", "1000", "100", "10000", "500"),
    ("Сколько минут в одном часе?", "60", "30", "100", "90"),
    ("Сколько секунд в одной минуте?", "60", "30", "100", "24"),
    ("Сколько часов в сутках?", "24", "12", "30", "60"),
    ("Сколько дней в високосном году?", "366", "365", "364", "367"),
    ("Сколько дней в неделе?", "7", "5", "6", "8"),
    ("Как называется число, которое делится на 2 без остатка?", "Чётное", "Нечётное", "Простое", "Отрицательное"),
    ("Какое число не является ни простым, ни составным?", "1", "2", "3", "4"),
    ("Сколько будет 2 в степени 5?", "32", "10", "25", "16"),
    ("Сколько будет 3 в квадрате?", "9", "6", "12", "3"),
    ("Сколько будет 5 в квадрате?", "25", "10", "20", "15"),
    ("Чему равна площадь квадрата со стороной 5?", "25", "10", "20", "15"),
    ("Чему равен периметр квадрата со стороной 4?", "16", "8", "12", "20"),
    ("Сколько будет 50% от 200?", "100", "50", "150", "20"),
    ("Сколько будет 10% от 500?", "50", "10", "100", "5"),
    ("Сколько будет половина от 100?", "50", "25", "75", "20"),
    ("Сколько будет четверть от 80?", "20", "40", "25", "15"),
    ("Какое число больше: 0,5 или 0,05?", "0,5", "0,05", "Они равны", "0,005"),
    ("Сколько будет −5 + 8?", "3", "−3", "13", "−13"),
    ("Сколько будет −10 × (−2)?", "20", "−20", "−12", "12"),
    ("Сколько будет 0 × 100?", "0", "100", "10", "1"),
    ("Чему равно 2 + 2 × 2?", "6", "8", "4", "10"),
    ("Чему равно (2 + 2) × 2?", "8", "6", "4", "10"),
    ("Как называется прибор для измерения углов?", "Транспортир", "Линейка", "Циркуль", "Термометр"),
    ("Как называется прибор для черчения окружностей?", "Циркуль", "Линейка", "Транспортир", "Угольник"),
    ("Сколько граней у куба?", "6", "4", "8", "12"),
    ("Сколько рёбер у куба?", "12", "6", "8", "16"),
    ("Какая фигура не имеет углов?", "Круг", "Квадрат", "Треугольник", "Ромб"),
    ("Как называется сумма длин всех сторон фигуры?", "Периметр", "Площадь", "Объём", "Диагональ"),
    ("Сколько будет 6 × 7?", "42", "36", "48", "49"),
    ("Сколько будет 8 × 8?", "64", "56", "72", "63"),
    ("Сколько будет 81 ÷ 9?", "9", "8", "7", "11"),
    ("Сколько будет 100 ÷ 4?", "25", "20", "40", "50"),
    ("Сколько будет 1000 − 1?", "999", "990", "998", "1001"),
    ("Сколько будет 11 × 11?", "121", "111", "132", "101"),
    ("Какое число следует после 99?", "100", "98", "101", "999"),
    ("Какое число стоит перед 50?", "49", "51", "48", "40"),
    ("Сколько будет 3 × 3 × 3?", "27", "9", "18", "81"),
    ("Как называется половина круга?", "Полукруг", "Квадрат", "Овал", "Сектор"),
    ("Сколько будет 45 + 55?", "100", "90", "110", "95"),
    ("Сколько будет 72 ÷ 8?", "9", "8", "7", "12"),
    # --- География ---
    ("Столица России?", "Москва", "Санкт-Петербург", "Новосибирск", "Казань"),
    ("Столица Франции?", "Париж", "Лион", "Марсель", "Ницца"),
    ("Столица Германии?", "Берлин", "Мюнхен", "Гамбург", "Бонн"),
    ("Столица Италии?", "Рим", "Милан", "Венеция", "Неаполь"),
    ("Столица Испании?", "Мадрид", "Барселона", "Валенсия", "Севилья"),
    ("Столица Японии?", "Токио", "Осака", "Киото", "Нагоя"),
    ("Столица Китая?", "Пекин", "Шанхай", "Гонконг", "Тайбэй"),
    ("Столица США?", "Вашингтон", "Нью-Йорк", "Лос-Анджелес", "Чикаго"),
    ("Столица Великобритании?", "Лондон", "Манчестер", "Ливерпуль", "Эдинбург"),
    ("Столица Египта?", "Каир", "Александрия", "Гиза", "Луксор"),
    ("Столица Турции?", "Анкара", "Стамбул", "Измир", "Анталья"),
    ("Столица Казахстана?", "Астана", "Алматы", "Шымкент", "Караганда"),
    ("Столица Беларуси?", "Минск", "Гомель", "Брест", "Витебск"),
    ("Столица Украины?", "Киев", "Харьков", "Одесса", "Львов"),
    ("Столица Канады?", "Оттава", "Торонто", "Ванкувер", "Монреаль"),
    ("Столица Австралии?", "Канберра", "Сидней", "Мельбурн", "Брисбен"),
    ("Столица Бразилии?", "Бразилиа", "Рио-де-Жанейро", "Сан-Паулу", "Салвадор"),
    ("Столица Швеции?", "Стокгольм", "Осло", "Хельсинки", "Копенгаген"),
    ("Столица Норвегии?", "Осло", "Стокгольм", "Берген", "Хельсинки"),
    ("Столица Финляндии?", "Хельсинки", "Осло", "Стокгольм", "Таллин"),
    ("Столица Польши?", "Варшава", "Краков", "Гданьск", "Вроцлав"),
    ("Столица Греции?", "Афины", "Салоники", "Спарта", "Ираклион"),
    ("Столица Индии?", "Нью-Дели", "Мумбаи", "Калькутта", "Бангалор"),
    ("Столица ОАЭ?", "Абу-Даби", "Дубай", "Шарджа", "Аджман"),
    ("Столица Мексики?", "Мехико", "Гвадалахара", "Монтеррей", "Канкун"),
    ("Самый большой океан на Земле?", "Тихий", "Атлантический", "Индийский", "Северный Ледовитый"),
    ("Самое глубокое озеро в мире?", "Байкал", "Каспийское море", "Танганьика", "Виктория"),
    ("Самая высокая гора в мире?", "Эверест", "Эльбрус", "Килиманджаро", "Монблан"),
    ("Самая высокая гора России?", "Эльбрус", "Казбек", "Эверест", "Монблан"),
    ("Самая большая жаркая пустыня в мире?", "Сахара", "Гоби", "Каракумы", "Калахари"),
    ("Самое большое озеро в мире?", "Каспийское море", "Байкал", "Верхнее", "Виктория"),
    ("Самый маленький океан?", "Северный Ледовитый", "Индийский", "Атлантический", "Тихий"),
    ("На каком материке находится Россия?", "Евразия", "Африка", "Северная Америка", "Австралия"),
    ("Сколько материков на Земле?", "6", "5", "7", "4"),
    ("Самый большой материк?", "Евразия", "Африка", "Северная Америка", "Антарктида"),
    ("Самый маленький материк?", "Австралия", "Европа", "Антарктида", "Южная Америка"),
    ("Самый холодный материк?", "Антарктида", "Африка", "Евразия", "Австралия"),
    ("Самый жаркий материк?", "Африка", "Австралия", "Южная Америка", "Азия"),
    ("Самый большой остров в мире?", "Гренландия", "Мадагаскар", "Борнео", "Новая Гвинея"),
    ("Какой океан омывает запад Европы?", "Атлантический", "Тихий", "Индийский", "Северный Ледовитый"),
    ("Какой пролив разделяет Россию и США?", "Берингов", "Гибралтарский", "Ла-Манш", "Босфор"),
    ("Какой город называют Северной столицей России?", "Санкт-Петербург", "Москва", "Новгород", "Архангельск"),
    ("На какой реке стоит Москва?", "Москва-река", "Волга", "Нева", "Дон"),
    ("На какой реке стоит Санкт-Петербург?", "Нева", "Волга", "Дон", "Обь"),
    ("На какой реке стоит Казань?", "Волга", "Обь", "Енисей", "Дон"),
    ("На какой реке стоит Новосибирск?", "Обь", "Волга", "Енисей", "Лена"),
    ("На какой реке стоит Ростов-на-Дону?", "Дон", "Волга", "Кубань", "Обь"),
    ("Самая длинная река Европы?", "Волга", "Дунай", "Днепр", "Дон"),
    ("Самая большая страна по площади?", "Россия", "Канада", "Китай", "США"),
    ("Самая маленькая страна в мире?", "Ватикан", "Монако", "Сан-Марино", "Мальта"),
    # --- История ---
    ("В каком году началась Великая Отечественная война?", "1941", "1939", "1945", "1914"),
    ("В каком году закончилась Великая Отечественная война?", "1945", "1943", "1944", "1946"),
    ("Кто первым полетел в космос?", "Юрий Гагарин", "Нил Армстронг", "Герман Титов", "Сергей Королёв"),
    ("В каком году Гагарин полетел в космос?", "1961", "1957", "1965", "1969"),
    ("Как называлась первая советская орбитальная станция?", "Салют", "Мир", "МКС", "Союз"),
    ("В каком году распался СССР?", "1991", "1989", "1993", "1985"),
    ("Кто был первым президентом Российской Федерации?", "Борис Ельцин", "Михаил Горбачёв", "Владимир Путин", "Борис Годунов"),
    ("Кто был первым президентом США?", "Джордж Вашингтон", "Томас Джефферсон", "Авраам Линкольн", "Бенджамин Франклин"),
    ("В каком году США провозгласили независимость?", "1776", "1775", "1789", "1765"),
    ("В каком году произошла Октябрьская революция в России?", "1917", "1905", "1918", "1921"),
    ("Какая династия правила Россией до 1917 года?", "Романовы", "Рюриковичи", "Бурбоны", "Габсбурги"),
    ("Кто основал Москву по летописи?", "Юрий Долгорукий", "Иван Калита", "Андрей Боголюбский", "Дмитрий Донской"),
    ("В каком году произошла Куликовская битва?", "1380", "1240", "1480", "1410"),
    ("Кто руководил русским войском в Куликовской битве?", "Дмитрий Донской", "Александр Невский", "Иван Грозный", "Пётр I"),
    ("При каком князе Русь приняла христианство?", "Владимир Красное Солнышко", "Ярослав Мудрый", "Иван Калита", "Александр Невский"),
    ("В каком году произошло Ледовое побоище?", "1242", "1223", "1380", "1299"),
    ("С кем сражался Александр Невский на Чудском озере?", "С немецкими рыцарями", "С монголами", "С турками", "С поляками"),
    ("Как называлась крепость, которую в 1941 году обороняли советские солдаты?", "Брестская", "Петропавловская", "Орешек", "Кронштадт"),
    ("В каком году началась Первая мировая война?", "1914", "1917", "1918", "1905"),
    ("В каком году закончилась Вторая мировая война?", "1945", "1944", "1946", "1943"),
    ("Какой город был столицей Российской империи до 1918 года?", "Санкт-Петербург", "Москва", "Киев", "Нижний Новгород"),
    ("В каком году была основана Российская академия наук?", "1724", "1755", "1682", "1812"),
    ("Кто был первым русским императором?", "Пётр I", "Иван Грозный", "Александр I", "Николай II"),
    ("Как называют Петра I за его реформы?", "Великий", "Грозный", "Мудрый", "Освободитель"),
    ("Как называлась война России с Наполеоном 1812 года?", "Отечественная", "Крымская", "Гражданская", "Северная"),
    ("Кто командовал русской армией в Бородинском сражении?", "Кутузов", "Суворов", "Жуков", "Нахимов"),
    ("Какую крепость взял Суворов в 1790 году?", "Измаил", "Очаков", "Варна", "Плевна"),
    ("В каком году Пётр I основал Санкт-Петербург?", "1703", "1712", "1721", "1698"),
    ("Как называют эпоху правления Екатерины II?", "Золотой век", "Смутное время", "Оттепель", "Серебряный век"),
    ("Какой город называют «матерью городов русских»?", "Киев", "Москва", "Новгород", "Владимир"),
    ("Кто из русских царей был прозван Грозным?", "Иван IV", "Пётр I", "Павел I", "Николай II"),
    ("Как называлось собрание представителей сословий в России?", "Земский собор", "Сенат", "Синод", "Парламент"),
    ("Какой титул носил правитель Золотой Орды?", "Хан", "Царь", "Король", "Халиф"),
    ("Кто разбил Золотую Орду в 1480 году?", "Иван III", "Иван IV", "Пётр I", "Дмитрий Донской"),
    ("Как называется период смуты в России в начале XVII века?", "Смутное время", "Оттепель", "Застой", "Перестройка"),
    # --- Русский язык и литература ---
    ("Сколько букв в русском алфавите?", "33", "32", "31", "34"),
    ("Сколько гласных букв в русском алфавите?", "10", "6", "8", "12"),
    ("Сколько согласных букв в русском алфавите?", "21", "33", "20", "23"),
    ("Какая буква в русском алфавите первая?", "А", "Б", "Я", "В"),
    ("Какая буква в русском алфавите последняя?", "Я", "Ю", "Ь", "Э"),
    ("Какая часть речи обозначает предмет?", "Существительное", "Глагол", "Прилагательное", "Наречие"),
    ("Какая часть речи обозначает действие?", "Глагол", "Существительное", "Прилагательное", "Местоимение"),
    ("Какая часть речи обозначает признак предмета?", "Прилагательное", "Глагол", "Числительное", "Наречие"),
    ("Сколько падежей в русском языке?", "6", "5", "7", "8"),
    ("Какое из слов — синоним слова «храбрый»?", "Смелый", "Трусливый", "Ленивый", "Глупый"),
    ("Какое из слов — антоним слова «добрый»?", "Злой", "Хороший", "Весёлый", "Милый"),
    ("Какой знак препинания ставят в конце вопросительного предложения?", "Вопросительный знак", "Точка", "Восклицательный знак", "Запятая"),
    ("Как называется главный член предложения, отвечающий на вопросы «кто? что?»?", "Подлежащее", "Сказуемое", "Дополнение", "Определение"),
    ("Как называется главный член предложения, отвечающий на вопрос «что делает?»?", "Сказуемое", "Подлежащее", "Дополнение", "Обстоятельство"),
    ("Как называется раздел русского языка, изучающий звуки?", "Фонетика", "Морфология", "Синтаксис", "Лексика"),
    ("Кто написал «Евгения Онегина»?", "Александр Пушкин", "Михаил Лермонтов", "Николай Гоголь", "Фёдор Достоевский"),
    ("Кто написал «Войну и мир»?", "Лев Толстой", "Фёдор Достоевский", "Иван Тургенев", "Антон Чехов"),
    ("Кто написал «Преступление и наказание»?", "Фёдор Достоевский", "Лев Толстой", "Максим Горький", "Иван Бунин"),
    ("Кто написал «Мёртвые души»?", "Николай Гоголь", "Александр Пушкин", "Иван Гончаров", "Михаил Салтыков-Щедрин"),
    ("Кто написал «Героя нашего времени»?", "Михаил Лермонтов", "Александр Пушкин", "Николай Некрасов", "Иван Тургенев"),
    ("Кто написал «Отцы и дети»?", "Иван Тургенев", "Лев Толстой", "Фёдор Достоевский", "Антон Чехов"),
    ("Кто написал «Вишнёвый сад»?", "Антон Чехов", "Александр Островский", "Максим Горький", "Михаил Булгаков"),
    ("Кто написал «Мастера и Маргариту»?", "Михаил Булгаков", "Владимир Маяковский", "Илья Ильф", "Виктор Пелевин"),
    ("Кто автор «Сказки о рыбаке и рыбке»?", "Александр Пушкин", "Корней Чуковский", "Ганс Христиан Андерсен", "Братья Гримм"),
    ("Кто написал «Муху-Цокотуху»?", "Корней Чуковский", "Самуил Маршак", "Агния Барто", "Сергей Михалков"),
    ("Кто автор басни «Ворона и лисица»?", "Иван Крылов", "Александр Пушкин", "Лев Толстой", "Денис Давыдов"),
    ("Кто написал роман «Обломов»?", "Иван Гончаров", "Иван Тургенев", "Фёдор Достоевский", "Николай Гоголь"),
    ("Кто автор стихотворения «Бородино»?", "Михаил Лермонтов", "Александр Пушкин", "Николай Некрасов", "Сергей Есенин"),
    ("Кто автор поэмы «Руслан и Людмила»?", "Александр Пушкин", "Василий Жуковский", "Михаил Лермонтов", "Николай Гоголь"),
    ("Кто написал «Тимур и его команда»?", "Аркадий Гайдар", "Корней Чуковский", "Самуил Маршак", "Николай Носов"),
    ("Кто написал «Незнайку»?", "Николай Носов", "Корней Чуковский", "Эдуард Успенский", "Самуил Маршак"),
    ("Кто написал «Чебурашку»?", "Эдуард Успенский", "Николай Носов", "Корней Чуковский", "Агния Барто"),
    ("Как зовут главного героя «Мёртвых душ»?", "Чичиков", "Обломов", "Раскольников", "Печорин"),
    ("Как зовут главного героя «Героя нашего времени»?", "Печорин", "Онегин", "Чацкий", "Базаров"),
    ("Как зовут главного героя «Преступления и наказания»?", "Родион Раскольников", "Евгений Онегин", "Илья Обломов", "Андрей Болконский"),
    ("Из какого произведения строка «У лукоморья дуб зелёный»?", "Руслан и Людмила", "Евгений Онегин", "Сказка о царе Салтане", "Бородино"),
    ("Какое произведение написал Александр Грибоедов?", "Горе от ума", "Евгений Онегин", "Ревизор", "Бедные люди"),
    ("Кто написал «Ревизора»?", "Николай Гоголь", "Александр Грибоедов", "Александр Островский", "Антон Чехов"),
    ("Кто автор «Двенадцати стульев»?", "Илья Ильф и Евгений Петров", "Михаил Булгаков", "Аркадий Гайдар", "Михаил Зощенко"),
    ("Как называют человека, который пишет стихи?", "Поэт", "Прозаик", "Драматург", "Критик"),
    ("Как называется краткое поучительное произведение с моралью?", "Басня", "Роман", "Поэма", "Повесть"),
    ("Как называется разговор двух и более лиц в литературном произведении?", "Диалог", "Монолог", "Эпилог", "Пролог"),
    ("Как называется начальная часть произведения, вводящая в сюжет?", "Экспозиция", "Эпилог", "Развязка", "Кульминация"),
    ("Как называется момент наивысшего напряжения в произведении?", "Кульминация", "Развязка", "Эпилог", "Экспозиция"),
    ("Как называется заключительная часть произведения?", "Эпилог", "Пролог", "Кульминация", "Завязка"),
    # --- Наука ---
    ("Какой газ мы вдыхаем для жизни?", "Кислород", "Азот", "Углекислый газ", "Водород"),
    ("Из каких газов состоит вода?", "Водород и кислород", "Кислород и углерод", "Водород и азот", "Гелий и кислород"),
    ("Какой газ преобладает в атмосфере Земли?", "Азот", "Кислород", "Углекислый газ", "Аргон"),
    ("Сколько планет в Солнечной системе?", "8", "9", "7", "10"),
    ("Какая планета самая близкая к Солнцу?", "Меркурий", "Венера", "Земля", "Марс"),
    ("Какая планета самая большая в Солнечной системе?", "Юпитер", "Сатурн", "Нептун", "Земля"),
    ("Какая планета известна своими кольцами?", "Сатурн", "Юпитер", "Марс", "Венера"),
    ("Какую планету называют красной?", "Марс", "Венера", "Юпитер", "Меркурий"),
    ("Единственный спутник Земли?", "Луна", "Фобос", "Титан", "Европа"),
    ("Что является центром Солнечной системы?", "Солнце", "Земля", "Юпитер", "Луна"),
    ("Как называется ближайшая к Земле звезда?", "Солнце", "Сириус", "Полярная звезда", "Вега"),
    ("Как называется наука о небесных телах?", "Астрономия", "Астрология", "Геология", "Биология"),
    ("Как называется наука о живых организмах?", "Биология", "География", "Химия", "Физика"),
    ("Как называется наука о веществах и их превращениях?", "Химия", "Биология", "Физика", "Геометрия"),
    ("Какой орган качает кровь в организме человека?", "Сердце", "Печень", "Лёгкие", "Желудок"),
    ("Какой орган отвечает за дыхание?", "Лёгкие", "Сердце", "Печень", "Почки"),
    ("Сколько костей в теле взрослого человека?", "206", "200", "212", "300"),
    ("Какого цвета кровь человека?", "Красная", "Синяя", "Зелёная", "Жёлтая"),
    ("Какой витамин вырабатывается под воздействием солнца?", "Витамин D", "Витамин C", "Витамин A", "Витамин B12"),
    ("Какой витамин в большом количестве содержится в лимоне?", "Витамин C", "Витамин D", "Витамин K", "Витамин B6"),
    ("Какой орган человека самый большой?", "Кожа", "Печень", "Сердце", "Мозг"),
    ("Сколько зубов у взрослого человека?", "32", "28", "30", "36"),
    ("Какой орган называют «командным центром» организма?", "Мозг", "Сердце", "Желудок", "Печень"),
    ("Какой газ человек выдыхает?", "Углекислый газ", "Кислород", "Азот", "Гелий"),
    ("При какой температуре вода кипит при нормальном давлении?", "100 °C", "50 °C", "0 °C", "200 °C"),
    ("При какой температуре вода замерзает?", "0 °C", "100 °C", "−100 °C", "10 °C"),
    ("Как называется переход воды из жидкого состояния в газообразное?", "Испарение", "Плавление", "Замерзание", "Конденсация"),
    ("Как называется превращение воды в лёд?", "Замерзание", "Кипение", "Испарение", "Плавление"),
    ("Сколько агрегатных состояний вещества обычно выделяют?", "3", "2", "4", "5"),
    ("Какая сила притягивает предметы к Земле?", "Гравитация", "Магнетизм", "Трение", "Упругость"),
    ("Как называется прибор для измерения температуры?", "Термометр", "Барометр", "Спидометр", "Манометр"),
    ("Как называется прибор для измерения силы тока?", "Амперметр", "Вольтметр", "Термометр", "Барометр"),
    ("Какой цвет получится при смешении синего и жёлтого?", "Зелёный", "Оранжевый", "Фиолетовый", "Коричневый"),
    ("Какой цвет получится при смешении красного и синего?", "Фиолетовый", "Зелёный", "Оранжевый", "Белый"),
    ("Сколько цветов в радуге?", "7", "5", "6", "8"),
    ("У какой планеты самая высокая температура поверхности?", "Венера", "Меркурий", "Марс", "Земля"),
    ("Что обозначает формула H2O?", "Воду", "Соль", "Сахар", "Кислород"),
    ("Какой химический элемент обозначается символом O?", "Кислород", "Золото", "Водород", "Углерод"),
    ("Какой химический элемент обозначается символом Au?", "Золото", "Серебро", "Медь", "Алюминий"),
    ("Какой химический элемент обозначается символом Fe?", "Железо", "Фосфор", "Фтор", "Свинец"),
    ("Какой химический элемент обозначается символом H?", "Водород", "Гелий", "Кислород", "Азот"),
    ("Какой химический элемент обозначается символом C?", "Углерод", "Кальций", "Хлор", "Медь"),
    ("Какой химический элемент обозначается символом N?", "Азот", "Натрий", "Никель", "Неон"),
    ("Какой химический элемент обозначается символом Ag?", "Серебро", "Золото", "Аргон", "Алюминий"),
    ("Какой минерал самый твёрдый по шкале Мооса?", "Алмаз", "Гранит", "Кварц", "Железо"),
    ("Как называется процесс, при котором растения поглощают углекислый газ и выделяют кислород?", "Фотосинтез", "Дыхание", "Испарение", "Горение"),
    ("Какой газ нужен растениям для фотосинтеза?", "Углекислый газ", "Кислород", "Азот", "Гелий"),
    ("Как называется наука о погоде?", "Метеорология", "Астрономия", "Геология", "Ботаника"),
    ("Какой прибор помогает определить стороны света?", "Компас", "Термометр", "Барометр", "Линейка"),
    ("Сколько ног у насекомых?", "6", "8", "4", "10"),
    ("Сколько ног у паука?", "8", "6", "4", "10"),
    ("Как называется самая маленькая единица жизни?", "Клетка", "Атом", "Молекула", "Орган"),
    ("Какой элемент является основой органической жизни?", "Углерод", "Железо", "Кремний", "Гелий"),
    ("Какая планета Солнечной системы самая маленькая?", "Меркурий", "Марс", "Венера", "Нептун"),
    ("Один из спутников Марса — это...", "Фобос", "Титан", "Европа", "Луна"),
    ("В каких единицах измеряется температура?", "В градусах Цельсия", "В килограммах", "В метрах", "В секундах"),
    ("В каких единицах измеряется масса?", "В килограммах", "В литрах", "В метрах", "В секундах"),
    ("В каких единицах измеряется объём?", "В литрах", "В килограммах", "В метрах", "В градусах"),
    # --- Животные и природа ---
    ("Самое большое животное на Земле?", "Синий кит", "Африканский слон", "Жираф", "Косатка"),
    ("Самое быстрое наземное животное?", "Гепард", "Лев", "Лошадь", "Антилопа"),
    ("Самое высокое животное?", "Жираф", "Слон", "Верблюд", "Кит"),
    ("Какая птица не умеет летать?", "Страус", "Орёл", "Воробей", "Голубь"),
    ("Какая птица не умеет летать и живёт в Антарктиде?", "Пингвин", "Страус", "Фламинго", "Сова"),
    ("Какое животное называют царём зверей?", "Лев", "Тигр", "Медведь", "Слон"),
    ("Какое животное называют «кораблём пустыни»?", "Верблюд", "Лошадь", "Слон", "Осёл"),
    ("Сколько сердец у осьминога?", "3", "1", "2", "4"),
    ("Как называется детёныш коровы?", "Телёнок", "Жеребёнок", "Поросёнок", "Ягнёнок"),
    ("Как называется детёныш овцы?", "Ягнёнок", "Телёнок", "Козлёнок", "Поросёнок"),
    ("Как называется детёныш свиньи?", "Поросёнок", "Телёнок", "Жеребёнок", "Котёнок"),
    ("Как называется дом муравья?", "Муравейник", "Улей", "Нора", "Гнездо"),
    ("Как называется дом пчелы?", "Улей", "Муравейник", "Нора", "Дупло"),
    ("Какое животное впадает в спячку на зиму?", "Медведь", "Волк", "Заяц", "Лиса"),
    ("Какой зверь меняет белую шубку на серую?", "Заяц", "Волк", "Медведь", "Ёж"),
    ("Какое дерево даёт берёзовый сок?", "Берёза", "Дуб", "Ель", "Сосна"),
    ("Какой гриб считается ядовитым?", "Мухомор", "Белый гриб", "Лисичка", "Подберёзовик"),
    ("Какое дерево с белым стволом?", "Берёза", "Дуб", "Сосна", "Клён"),
    ("Как называются листья сосны?", "Хвоинки", "Пушинки", "Чешуйки", "Лопасти"),
    ("Сколько крыльев у пчелы?", "4", "2", "6", "8"),
    ("Сколько лап у кошки?", "4", "2", "6", "8"),
    ("Какое животное носит иголки на спине?", "Ёж", "Бобёр", "Заяц", "Барсук"),
    ("Какое животное — ближайший родственник человека?", "Обезьяна", "Собака", "Кошка", "Лошадь"),
    ("Какое животное живёт в воде и дышит жабрами?", "Рыба", "Дельфин", "Кит", "Утка"),
    ("Как называется самая большая рыба?", "Китовая акула", "Белая акула", "Щука", "Осётр"),
    ("Какой зверь запасает орехи на зиму?", "Белка", "Волк", "Лиса", "Медведь"),
    ("Какая птица символизирует мир?", "Голубь", "Воробей", "Орёл", "Ворона"),
    ("Как называется птичий дом?", "Гнездо", "Нора", "Улей", "Дупло"),
    ("Какое животное может сворачиваться в клубок?", "Ёж", "Заяц", "Лось", "Тигр"),
    ("Как называется большая австралийская птица, которая не летает?", "Эму", "Киви", "Страус", "Пингвин"),
    ("Какое насекомое даёт мёд?", "Пчела", "Оса", "Муха", "Муравей"),
    ("Какое животное называют «лучшим другом человека»?", "Собака", "Кошка", "Лошадь", "Попугай"),
    # --- Космос ---
    ("Как называется наша галактика?", "Млечный Путь", "Андромеда", "Туманность Ориона", "Большая Медведица"),
    ("Кто первым вышел в открытый космос?", "Алексей Леонов", "Юрий Гагарин", "Нил Армстронг", "Герман Титов"),
    ("Первая женщина-космонавт?", "Валентина Терешкова", "Светлана Савицкая", "Салли Райд", "Елена Кондакова"),
    ("Ближайшая к нам большая галактика?", "Андромеда", "Треугольник", "Большое Магелланово Облако", "Водоворот"),
    ("В каком году был запущен первый искусственный спутник Земли?", "1957", "1961", "1955", "1969"),
    ("Как назывался первый искусственный спутник Земли?", "Спутник-1", "Союз-1", "Восток-1", "Аполлон-1"),
    ("Как называлась ракета, на которой Гагарин полетел в космос?", "Восток", "Союз", "Протон", "Энергия"),
    ("Кто первым ступил на Луну?", "Нил Армстронг", "Юрий Гагарин", "Эдвин Олдрин", "Майкл Коллинз"),
    ("В каком году человек впервые ступил на Луну?", "1969", "1961", "1971", "1965"),
    ("Самая яркая звезда на ночном небе Земли?", "Сириус", "Полярная", "Вега", "Альдебаран"),
    ("Как называется явление, когда Луна закрывает Солнце?", "Солнечное затмение", "Лунное затмение", "Закат", "Метеоритный дождь"),
    ("Как называется путь, по которому планета движется вокруг Солнца?", "Орбита", "Ось", "Меридиан", "Экватор"),
    ("Сколько суток в невисокосном году?", "365", "366", "360", "364"),
    ("Есть ли кольца у Сатурна?", "Да", "Нет", "Только у Юпитера", "Только у Марса"),
    ("Как называется небесное тело с ярким хвостом?", "Комета", "Звезда", "Планета", "Спутник"),
    # --- Кино, мультфильмы и музыка ---
    ("Кто автор книг о Гарри Поттере?", "Джоан Роулинг", "Стивен Кинг", "Джон Толкин", "Жюль Верн"),
    ("Сколько частей в основной серии фильмов о Гарри Поттере?", "8", "7", "9", "6"),
    ("Как зовут главу семьи в «Симпсонах»?", "Гомер", "Барт", "Лиза", "Мэгги"),
    ("Как зовут кота из «Простоквашино»?", "Матроскин", "Леопольд", "Том", "Гарфилд"),
    ("Как зовут почтальона из «Простоквашино»?", "Печкин", "Матроскин", "Шарик", "Фёдор"),
    ("Как зовут пса из «Простоквашино»?", "Шарик", "Бобик", "Барбос", "Мухтар"),
    ("Как зовут мальчика из «Простоквашино»?", "Дядя Фёдор", "Дядя Стёпа", "Дядя Ваня", "Дядя Миша"),
    ("Кого в «Ну, погоди!» волк пытается поймать?", "Зайца", "Кота", "Медведя", "Лису"),
    ("Кто из котов любил говорить «Ребята, давайте жить дружно!»?", "Леопольд", "Матроскин", "Том", "Гарфилд"),
    ("Как зовут медведя из «Винни-Пуха»?", "Винни-Пух", "Пятачок", "Тигра", "Иа"),
    ("Как зовут поросёнка — друга Винни-Пуха?", "Пятачок", "Тигра", "Кролик", "Сова"),
    ("Как зовут ослика из «Винни-Пуха»?", "Иа", "Тигра", "Кролик", "Пятачок"),
    ("Как зовут русалочку из мультфильма Disney?", "Ариэль", "Белль", "Жасмин", "Аврора"),
    ("Как зовут отца Симбы в «Короле льва»?", "Муфаса", "Шрам", "Тимон", "Пумба"),
    ("Как зовут львёнка — главного героя «Короля льва»?", "Симба", "Муфаса", "Шрам", "Тимон"),
    ("Кто из смешариков — медведь?", "Копатыч", "Ёжик", "Крош", "Бараш"),
    ("Кто из смешариков — заяц?", "Крош", "Ёжик", "Нюша", "Совунья"),
    ("Как зовут кота из «Шрека»?", "Кот в сапогах", "Матроскин", "Леопольд", "Том"),
    ("Кто такой Шрек по виду?", "Огр", "Великан", "Дракон", "Рыцарь"),
    ("Как зовут друга Шрека — осла?", "Осёл", "Конь", "Мустанг", "Пони"),
    ("Кто написал музыку к балету «Щелкунчик»?", "Пётр Чайковский", "Сергей Рахманинов", "Михаил Глинка", "Игорь Стравинский"),
    ("Кто написал балет «Лебединое озеро»?", "Пётр Чайковский", "Модест Мусоргский", "Николай Римский-Корсаков", "Сергей Прокофьев"),
    ("Кто написал «Лунную сонату»?", "Людвиг ван Бетховен", "Вольфганг Моцарт", "Иоганн Бах", "Фредерик Шопен"),
    ("Сколько струн у классической гитары?", "6", "4", "7", "5"),
    ("Сколько нот в одной октаве?", "7", "5", "12", "8"),
    ("Как называется человек, который руководит оркестром?", "Дирижёр", "Композитор", "Солист", "Оператор"),
    ("Какой музыкальный инструмент имеет 88 клавиш?", "Фортепиано", "Гитара", "Скрипка", "Флейта"),
    # --- Спорт ---
    ("Сколько игроков одной команды на поле в футболе?", "11", "10", "12", "9"),
    ("Сколько игроков одной команды на площадке в баскетболе?", "5", "6", "7", "4"),
    ("Сколько игроков одной команды на площадке в волейболе?", "6", "5", "7", "8"),
    ("Как называется спортивное сооружение для игры в футбол?", "Стадион", "Бассейн", "Корт", "Каток"),
    ("Как часто проводятся летние Олимпийские игры?", "Раз в 4 года", "Раз в 2 года", "Каждый год", "Раз в 5 лет"),
    ("В какой стране прошли первые Олимпийские игры современности?", "Греция", "Франция", "Англия", "Италия"),
    ("Как называется бег на короткую дистанцию?", "Спринт", "Марафон", "Эстафета", "Кросс"),
    ("Как называется бег на дистанцию 42 км?", "Марафон", "Спринт", "Кросс", "Эстафета"),
    ("Сколько колец на олимпийском флаге?", "5", "4", "6", "3"),
    ("Какого цвета кольца НЕТ на олимпийском флаге?", "Белого", "Синего", "Красного", "Зелёного"),
    ("В какой игре есть шах и мат?", "Шахматы", "Шашки", "Нарды", "Домино"),
    ("Сколько клеток на шахматной доске?", "64", "100", "81", "49"),
    ("Сколько фигур у каждого игрока в начале партии в шахматы?", "16", "12", "20", "10"),
    ("Как называют три гола одного игрока в футболе?", "Хет-трик", "Пенальти", "Аут", "Дубль"),
    ("Как называется единоборство двух спортсменов на ринге?", "Бокс", "Фехтование", "Плавание", "Лыжи"),
    ("Что бросают в баскетбольное кольцо?", "Мяч", "Шайбу", "Копьё", "Диск"),
    # --- Еда ---
    ("Из чего делают картошку фри?", "Из картофеля", "Из моркови", "Из риса", "Из капусты"),
    ("Какой продукт делают из молока?", "Сыр", "Хлеб", "Мука", "Рис"),
    ("Какой напиток делают из винограда?", "Вино", "Кофе", "Чай", "Квас"),
    ("Что добавляют в чай для сладости?", "Сахар", "Соль", "Перец", "Уксус"),
    ("Как называется суп из свёклы?", "Борщ", "Щи", "Рассольник", "Солянка"),
    ("Какое итальянское блюдо круглое, с сыром и помидорами?", "Пицца", "Паста", "Ризотто", "Лазанья"),
    ("Какой фрукт жёлтый и изогнутый?", "Банан", "Яблоко", "Груша", "Апельсин"),
    ("Какой овощ бывает бордовым и растёт в земле?", "Свёкла", "Огурец", "Помидор", "Кабачок"),
    ("Из какой крупы варят рисовую кашу?", "Из риса", "Из гречки", "Из пшена", "Из перловки"),
    ("Из чего делают омлет?", "Из яиц", "Из муки", "Из риса", "Из картофеля"),
    # --- Логика и загадки ---
    ("Если у стола отпилить один угол, сколько углов останется?", "5", "3", "4", "6"),
    ("Что тяжелее: килограмм железа или килограмм ваты?", "Они равны", "Железо", "Вата", "Зависит от погоды"),
    ("Сколько месяцев в году имеют 28 дней?", "Все 12", "1", "2", "3"),
    ("Сколько яблок у тебя останется, если ты съешь два из трёх?", "1", "2", "3", "0"),
    ("Существует ли число, которое при умножении на 0 даёт 5?", "Такого числа нет", "0", "5", "1"),
    ("Продолжи ряд: 2, 4, 8, 16, ?", "32", "24", "20", "18"),
    ("Продолжи ряд: 1, 3, 5, 7, ?", "9", "8", "10", "11"),
    ("Продолжи ряд: 1, 1, 2, 3, 5, 8, ?", "13", "10", "12", "11"),
    ("Сколько будет 2 + 2 × 0?", "2", "4", "0", "1"),
    ("Если 3 кошки ловят 3 мышей за 3 минуты, сколько кошек нужно, чтобы поймать 6 мышей за 6 минут?", "3", "6", "2", "12"),
    ("У фермера 17 овец, все кроме 9 убежали. Сколько осталось?", "9", "8", "17", "0"),
    ("Сколько будет 10 − 5 × 2?", "0", "10", "5", "20"),
    ("На что похожа половина апельсина?", "На другую половину апельсина", "На яблоко", "На банан", "На арбуз"),
    ("Что всегда перед тобой, но ты его не видишь?", "Будущее", "Прошлое", "Небо", "Зеркало"),
    ("Сколько концов у двух палок?", "4", "2", "3", "5"),
    ("Какое число лишнее: 2, 4, 6, 9?", "9", "2", "4", "6"),
)


def quiz_active_view(guild_id: int) -> "QuizView | None":
    view = QUIZ_ACTIVE.get(int(guild_id))
    if view is None:
        return None
    if getattr(view, "finished", False):
        QUIZ_ACTIVE.pop(int(guild_id), None)
        return None
    return view


class QuizView(discord.ui.View):
    """Квиз на 4 кнопки: кто первый ответит правильно — тот забирает обезьянок."""

    def __init__(self, guild_id: int, question: str, options: list[str], correct_index: int) -> None:
        super().__init__(timeout=QUIZ_TIMEOUT_SECONDS)
        self.guild_id = int(guild_id)
        self.question = question
        self.options = list(options)
        self.correct_index = int(correct_index)
        self.finished = False
        self.message = None
        self.attempted: set[int] = set()
        for index, option in enumerate(self.options):
            button = discord.ui.Button(
                label=str(option)[:80],
                style=discord.ButtonStyle.primary,
                row=index // 2,
            )
            button.callback = self._make_callback(index)
            self.add_item(button)

    def _make_callback(self, index: int):
        async def callback(interaction: discord.Interaction) -> None:
            await self.handle_answer(interaction, index)
        return callback

    async def _safe_ephemeral(self, interaction: discord.Interaction, text: str) -> None:
        try:
            await interaction.response.send_message(
                text, ephemeral=True, allowed_mentions=discord.AllowedMentions.none()
            )
        except discord.HTTPException:
            pass

    async def handle_answer(self, interaction: discord.Interaction, index: int) -> None:
        if self.finished:
            await self._safe_ephemeral(interaction, "⌛ Квиз уже завершён.")
            return
        user_id = int(interaction.user.id)
        if user_id in self.attempted:
            await self._safe_ephemeral(interaction, "⌛ Ты уже использовал свою попытку в этом квизе — она одна на человека.")
            return
        self.attempted.add(user_id)
        if int(index) != self.correct_index:
            await self._safe_ephemeral(interaction, "❌ Неверно! Попытка использована — в этом квизе у тебя была одна попытка.")
            return
        self.finished = True
        if QUIZ_ACTIVE.get(self.guild_id) is self:
            QUIZ_ACTIVE.pop(self.guild_id, None)
        self.stop()
        reward = random.randint(QUIZ_MIN_REWARD, QUIZ_MAX_REWARD)
        total = balance_add(self.guild_id, interaction.user.id, reward)
        name = getattr(interaction.user, "display_name", None) or getattr(interaction.user, "name", "победитель")
        safe = discord.utils.escape_markdown(str(name))[:64]
        correct_answer = self.options[self.correct_index]
        content = (
            f"✅ **{safe}** ответил правильно!\n"
            f"❓ {self.question}\n"
            f"✅ Правильный ответ: **{correct_answer}**\n"
            f"🎁 Награда: **{format_monkeys(reward)}**\n"
            f"🐵 Баланс: **{format_monkeys(total)}**"
        )
        try:
            await interaction.response.edit_message(content=content, embed=None, view=None)
        except discord.HTTPException:
            if self.message is not None:
                try:
                    await self.message.edit(content=content, embed=None, view=None)
                except discord.HTTPException:
                    pass

    async def on_timeout(self) -> None:
        if self.finished:
            return
        self.finished = True
        if QUIZ_ACTIVE.get(self.guild_id) is self:
            QUIZ_ACTIVE.pop(self.guild_id, None)
        if self.message is None:
            return
        correct_answer = self.options[self.correct_index]
        content = (
            "⌛ Время вышло! Никто не ответил.\n"
            f"❓ {self.question}\n"
            f"✅ Правильный ответ: **{correct_answer}**"
        )
        try:
            await self.message.edit(content=content, embed=None, view=None)
        except discord.HTTPException:
            pass


async def say_quiz(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    gid = int(ctx.guild.id)
    if quiz_active_view(gid) is not None:
        text = "🎯 Квиз уже идёт на этом сервере — дождись, пока он закончится!"
        if getattr(ctx, "interaction", None) is not None:
            try:
                await ctx.reply(text, ephemeral=True)
            except discord.HTTPException:
                pass
        else:
            await ctx.reply(text, allowed_mentions=discord.AllowedMentions.none())
        return
    question, correct, w1, w2, w3 = random.choice(QUIZ_QUESTIONS)
    options = [correct, w1, w2, w3]
    random.shuffle(options)
    correct_index = options.index(correct)
    view = QuizView(gid, question, options, correct_index)
    embed = image_embed("kviz", color=discord.Color.gold())
    embed.title = "🎯 Квиз!"
    embed.description = f"**{question}**\n\nВыбери правильный ответ — на раздумья **{QUIZ_TIMEOUT_SECONDS} секунд**."
    embed.set_footer(text="Правильный ответ приносит от 100 до 300 обезьянок 🐵")
    QUIZ_ACTIVE[gid] = view
    try:
        message = await ctx.reply(embed=embed, view=view, allowed_mentions=discord.AllowedMentions.none())
    except discord.HTTPException:
        QUIZ_ACTIVE.pop(gid, None)
        log.exception("Не удалось отправить квиз")
        return
    view.message = message


@bot.hybrid_command(name="квиз", description="Квиз: вопрос и 4 варианта ответа — победителю 100–300 обезьянок")
async def kviz_cmd(ctx: commands.Context) -> None:
    await say_quiz(ctx)


@bot.hybrid_command(name="опрос", description="Квиз: вопрос и 4 варианта ответа — победителю 100–300 обезьянок")
async def opros_cmd(ctx: commands.Context) -> None:
    await say_quiz(ctx)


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
    if random.random() < chance_get(ctx.guild.id if ctx.guild else None, "six_seven_love") / 100.0:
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
    steal_chance = min(0.95, chance_get(ctx.guild.id, "steal_success") / 100.0 + boost_bonus_for(ctx.guild.id, ctx.author.id, "thief"))
    if random.random() < steal_chance:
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


# ===================== МУСОР =====================

TRASH_COLOR = discord.Color.from_rgb(120, 160, 90)


def format_trash(grams: int) -> str:
    return format_mass(grams)


def trash_value(grams: int) -> int:
    """Сколько обезьянок дадут за мусор: 100 г = 10 обезьянок, то есть 1 обезьянка за 10 г."""
    return max(0, int(grams)) * TRASH_SELL_MONKEYS // TRASH_SELL_GRAMS


def parse_trash_grams(raw: str) -> int | None:
    text = str(raw or "").strip().casefold().replace(" ", "").replace("_", "")
    if not text:
        return None
    for suffix in ("граммов", "грамма", "грамм", "грам", "гр", "g", "г"):
        if text.endswith(suffix) and len(text) > len(suffix):
            text = text[: -len(suffix)]
            break
    return _to_int(text)


TICKET_DROP_CHANCE = 0.40


def build_trash_collect_embed(
    amount: int,
    total: int,
    ticket_found: bool = False,
    tickets_total: int = 0,
) -> discord.Embed:
    embed = image_embed("trash" if not ticket_found else "bilet", color=discord.Color.gold() if ticket_found else TRASH_COLOR)
    embed.title = "🗑️ Мусор собран! + 🎟️ ЛОТЕРЕЙНЫЙ БИЛЕТ!" if ticket_found else "🗑️ Мусор собран!"
    description = (
        f"Ты нарыл **{format_trash(amount)}** мусора! 🧹\n"
        f"🗑️ Всего у тебя: **{format_trash(total)}**\n\n"
        f"♻️ Продать: `!мусор продать` — 100 г = 10 обезьянок"
    )
    if ticket_found:
        description += (
            "\n\n# 🎟️✨ ЛОТЕРЕЙНЫЙ БИЛЕТ! ✨🎟️\n"
            "**ТЕБЕ ПОВЕЗЛО — В МУСОРЕ НАЙДЕН ЛОТЕРЕЙНЫЙ БИЛЕТ!** 🎉🎫\n"
            f"🎫 Всего билетов у тебя: **{tickets_total}**\n"
            "👉 **Чтобы открыть билет, напишите `!билет открыть`**"
        )
    embed.description = description
    return embed


def build_trash_view_embed(grams: int) -> discord.Embed:
    embed = image_embed("trash", color=TRASH_COLOR)
    embed.title = "🗑️ Твой мусор"
    embed.description = (
        f"У тебя **{format_trash(grams)}** мусора.\n"
        f"💰 Можно выручить: **{format_monkeys(trash_value(grams))}**\n\n"
        f"🧹 Собрать мусор: `!собрать мусор`\n"
        f"♻️ Продать всё: `!мусор продать`\n"
        f"♻️ Продать часть: `!мусор продать 500` (100 г = 10 обезьянок)"
    )
    return embed


def collect_trash(guild_id: int, user_id: int) -> tuple[int, int, bool, int]:
    amount = random.randint(TRASH_MIN_GRAMS, TRASH_MAX_GRAMS)
    total = progress_add(guild_id, user_id, "trash", amount)
    ticket_found = random.random() < chance_get(guild_id, "ticket_drop") / 100.0
    if ticket_found:
        tickets_total = progress_add(guild_id, user_id, "tickets", 1)
    else:
        tickets_total = int(progress_get(guild_id, user_id).get("tickets", 0) or 0)
    return amount, total, ticket_found, tickets_total


class CollectChoiceView(discord.ui.View):
    def __init__(self, author_id: int) -> None:
        super().__init__(timeout=180)
        self.author_id = author_id
        uid = f"{int(time.time() * 1000) % 10_000_000}{random.randint(1000, 9999)}"
        self.trash_button = discord.ui.Button(
            label="🗑️ Мусор",
            style=discord.ButtonStyle.success,
            custom_id=f"collect:{uid}:trash",
        )
        self.trash_button.callback = self.on_trash
        self.add_item(self.trash_button)

    async def on_trash(self, interaction: discord.Interaction) -> None:
        if interaction.user.id != self.author_id:
            try:
                await interaction.response.send_message(
                    "Это меню открыл другой участник — напиши `!собрать` сам 🙂", ephemeral=True
                )
            except discord.HTTPException:
                pass
            return
        guild = getattr(interaction, "guild", None)
        if guild is None:
            try:
                await interaction.response.send_message("Эта команда работает только на сервере.", ephemeral=True)
            except discord.HTTPException:
                pass
            return
        amount, total, ticket_found, tickets_total = collect_trash(guild.id, interaction.user.id)
        self.stop()
        await interaction.response.edit_message(
            embed=build_trash_collect_embed(amount, total, ticket_found, tickets_total), view=None
        )


async def say_collect(ctx: commands.Context, what_raw: str = "") -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    what = str(what_raw or "").strip().casefold()
    if not what:
        embed = image_embed("trash", color=TRASH_COLOR)
        embed.title = "🗑️ Что будем собирать?"
        embed.description = (
            "Пока в списке только **мусор**.\n"
            "Нажми кнопку ниже или напиши `!собрать мусор`."
        )
        await ctx.reply(
            embed=embed,
            view=CollectChoiceView(ctx.author.id),
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    if what not in ("мусор", "мусора", "мусорок", "trash"):
        await ctx.reply(
            "🗑️ Пока можно собрать только **мусор**: `!собрать мусор`.",
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    amount, total, ticket_found, tickets_total = collect_trash(ctx.guild.id, ctx.author.id)
    await ctx.reply(
        embed=build_trash_collect_embed(amount, total, ticket_found, tickets_total),
        allowed_mentions=discord.AllowedMentions.none(),
    )


async def say_trash(ctx: commands.Context, action_raw: str = "", amount_raw: str = "") -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    action = str(action_raw or "").strip().casefold()
    if not action:
        grams = progress_get(ctx.guild.id, ctx.author.id).get("trash", 0)
        await ctx.reply(embed=build_trash_view_embed(grams), allowed_mentions=discord.AllowedMentions.none())
        return
    if action in ("продать", "продажа", "сдать", "sell"):
        await sell_trash(ctx, amount_raw)
        return
    await ctx.reply(
        "🗑️ Напиши `!мусор` — показать мусор, `!собрать мусор` — собрать его "
        "или `!мусор продать` — продать (100 г = 10 обезьянок).",
        allowed_mentions=discord.AllowedMentions.none(),
    )


async def sell_trash(ctx: commands.Context, amount_raw: str = "") -> None:
    guild_id, user_id = ctx.guild.id, ctx.author.id
    have = int(progress_get(guild_id, user_id).get("trash", 0) or 0)
    if have <= 0:
        await ctx.reply("🗑️ У тебя нет мусора — сначала собери его: `!собрать мусор`.", allowed_mentions=discord.AllowedMentions.none())
        return
    raw = str(amount_raw or "").strip().casefold().replace(" ", "").replace("_", "").replace("ё", "е")
    if raw in ("", "все", "всё"):
        grams = have
    else:
        grams = parse_trash_grams(raw)
        if grams is None or grams <= 0:
            await ctx.reply("♻️ Напиши, сколько грамм продать: `!мусор продать 500` или `!мусор продать всё`.", allowed_mentions=discord.AllowedMentions.none())
            return
        if grams > have:
            await ctx.reply(f"🗑️ У тебя только **{format_trash(have)}** мусора — столько не продать.", allowed_mentions=discord.AllowedMentions.none())
            return
    monkeys = trash_value(grams)
    if monkeys <= 0:
        await ctx.reply(
            "♻️ Слишком мало мусора: минимум **10 г** — за них дадут 1 обезьянку (100 г = 10 обезьянок).",
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    progress_add(guild_id, user_id, "trash", -grams)
    new_balance = balance_add(guild_id, user_id, monkeys)
    left = have - grams
    embed = image_embed("trash", color=TRASH_COLOR)
    embed.title = "♻️ Мусор продан!"
    embed.description = (
        f"🗑️ Сдано мусора: **{format_trash(grams)}**\n"
        f"💰 Получено: **+{format_monkeys(monkeys)}**\n"
        f"🗑️ Осталось мусора: **{format_trash(left)}**\n"
        f"🐵 Баланс: **{format_monkeys(new_balance)}**"
    )
    await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="собрать", description="Собрать мусор (выбор: мусор)")
@app_commands.describe(what="Что собрать — пока только «мусор»")
async def sobrat_cmd(ctx: commands.Context, *, what: str = "") -> None:
    await say_collect(ctx, what)


@bot.hybrid_command(name="мусор", description="Показать мусор или продать его")
@app_commands.describe(action="Пусто — показать мусор, «продать» — продать", amount="Сколько грамм продать (пусто — всё)")
async def musor_cmd(ctx: commands.Context, action: str = "", amount: str = "") -> None:
    await say_trash(ctx, action, amount)


# ===================== ЛОТЕРЕЙНЫЕ БИЛЕТЫ =====================

TICKET_OPEN_COMMAND_NAME = "билет-открыть"
TICKET_OPEN_RE = re.compile(r"^[!/]\s*билеты?\s+открыть(?:\s|$)", re.IGNORECASE)

LOTTERY_WIN_CHANCE = 0.30
LOTTERY_PRIZES: tuple[tuple[str, int, float], ...] = (
    ("🐓", 100, 0.60),
    ("🐵", 250, 0.25),
    ("🐺", 500, 0.05),
    ("👾", 1000, 0.02),
    ("❤️", 2500, 0.01),
    ("💎", 5000, 0.001),
)
LOTTERY_LOSE_CHANCE = 1.0 - LOTTERY_WIN_CHANCE
LOTTERY_WEIGHT_TOTAL = sum(item[2] for item in LOTTERY_PRIZES)


def is_ticket_open_text(content: str) -> bool:
    return bool(TICKET_OPEN_RE.match((content or "").strip()))


def ticket_word(amount: int) -> str:
    n = abs(int(amount))
    last2 = n % 100
    last = n % 10
    if 11 <= last2 <= 14:
        return "билетов"
    if last == 1:
        return "билет"
    if 2 <= last <= 4:
        return "билета"
    return "билетов"


def format_tickets(amount: int) -> str:
    return f"{int(amount)} {ticket_word(amount)}"


def lottery_prizes_text() -> str:
    return "\n".join(
        f"{sym}{sym}{sym} — **{format_monkeys(reward)}**"
        for sym, reward, _weight in LOTTERY_PRIZES
    )


def lottery_draw(guild_id: int | None = None) -> tuple[list[str], int, bool]:
    """Разыгрывает билет: (3 эмодзи, приз, выигрыш_ли). Шансы и проигрыш скрыты от игроков."""
    win_chance = LOTTERY_WIN_CHANCE if guild_id is None else chance_get(guild_id, "lottery_win") / 100.0
    weights = [
        item[2] if guild_id is None else chance_get(guild_id, f"lottery_weight_{index}")
        for index, item in enumerate(LOTTERY_PRIZES)
    ]
    total = sum(weight for weight in weights if weight > 0)
    if total > 0 and random.random() < win_chance:
        roll = random.random() * total
        acc = 0.0
        for (sym, reward, _weight), weight in zip(LOTTERY_PRIZES, weights):
            acc += max(0.0, weight)
            if roll < acc:
                return [sym, sym, sym], int(reward), True
    symbols = [item[0] for item in LOTTERY_PRIZES]
    first = random.choice(symbols)
    second = random.choice([s for s in symbols if s != first])
    third = random.choice(symbols)
    combo = [first, second, third]
    random.shuffle(combo)
    return combo, 0, False


def ticket_prizes_block() -> str:
    return "### 🎁 Призы\n" + lottery_prizes_text()


class TicketView(discord.ui.LayoutView):
    """Лотерейный билет на Components V2: у каждого слота своя кнопка справа, призы — отдельным блоком."""

    def __init__(self, guild: Any, opener: Any, tickets_left: int | None = None) -> None:
        super().__init__(timeout=600)
        self.guild = guild
        self.opener = opener
        self.tickets_left = tickets_left
        self.symbols, self.reward, self.winner = lottery_draw(getattr(guild, "id", None))
        self.revealed: list[str | None] = [None, None, None]
        self.finished = False
        self.won: bool | None = None
        self.status = ""
        self.message = None
        self.buttons: list[discord.ui.Button] = []
        self.uid = f"{int(time.time() * 1000) % 10_000_000}{random.randint(1000, 9999)}"
        self._build()

    def _build(self) -> None:
        self.clear_items()
        self.buttons = []
        accent = discord.Color.gold()
        if self.finished:
            accent = discord.Color.green() if self.won else discord.Color.dark_gray()
        container = discord.ui.Container(accent_colour=accent)
        container.add_item(discord.ui.TextDisplay(
            "# 🎟️ Лотерейный билет\n"
            "**Три слота — три кнопки справа. Совпадут 3 эмодзи — забирай приз!**"
        ))
        if self.status:
            container.add_item(discord.ui.TextDisplay(self.status))
        container.add_item(discord.ui.Separator())
        container.add_item(discord.ui.TextDisplay("### 🔓 Твои слоты"))
        if self.finished:
            slot_lines = [
                f"**Слот {index + 1}** — {self.symbols[index]}" for index in range(3)
            ]
            container.add_item(discord.ui.TextDisplay("\n".join(slot_lines)))
        else:
            for index in range(3):
                sym = self.revealed[index]
                text = f"**Слот {index + 1}** — " + (f"{sym}" if sym else "❓ не открыт")
                if sym is not None:
                    button = discord.ui.Button(
                        label=str(sym),
                        style=discord.ButtonStyle.success,
                        disabled=True,
                        custom_id=f"ticket:{self.uid}:{index}",
                    )
                else:
                    button = discord.ui.Button(
                        label="❓ Открыть",
                        style=discord.ButtonStyle.primary,
                        custom_id=f"ticket:{self.uid}:{index}",
                    )
                button.callback = self._make_callback(index)
                self.buttons.append(button)
                container.add_item(discord.ui.Section(discord.ui.TextDisplay(text), accessory=button))
        container.add_item(discord.ui.Separator())
        container.add_item(discord.ui.TextDisplay(ticket_prizes_block()))
        footer = "Открывать слоты может только тот, кто открыл билет"
        if self.tickets_left is not None:
            footer = f"Билетов осталось: {self.tickets_left} · {footer}"
        container.add_item(discord.ui.TextDisplay("-# " + footer))
        self.add_item(container)

    def _make_callback(self, index: int):
        async def callback(interaction: discord.Interaction) -> None:
            await self.handle_open(interaction, index)
        return callback

    async def _safe_ephemeral(self, interaction: discord.Interaction, text: str) -> None:
        try:
            await interaction.response.send_message(
                text, ephemeral=True, allowed_mentions=discord.AllowedMentions.none()
            )
        except discord.HTTPException:
            pass

    async def handle_open(self, interaction: discord.Interaction, index: int) -> None:
        user = getattr(interaction, "user", None)
        if user is None or int(user.id) != int(self.opener.id):
            await self._safe_ephemeral(interaction, "🎟️ Это чужой билет! Открой свой: `!билет открыть`.")
            return
        if self.finished or self.revealed[index] is not None:
            await self._safe_ephemeral(interaction, "⌛ Этот слот уже открыт или билет завершён.")
            return
        self.revealed[index] = self.symbols[index]
        shown = [s for s in self.revealed if s is not None]
        mismatch = len(set(shown)) > 1
        all_open = all(s is not None for s in self.revealed)
        won = all_open and not mismatch
        if mismatch or won:
            self.finished = True
            self.won = bool(won)
            self.stop()
            final_slots = list(self.symbols)
            if won:
                total = balance_add(self.guild.id, self.opener.id, self.reward)
                self.status = (
                    "# 🎉 ВЫИГРЫШ!\n"
                    f"Совпали три эмодзи: {final_slots[0]} {final_slots[1]} {final_slots[2]}\n"
                    f"🎁 Приз: **+{format_monkeys(self.reward)}**\n"
                    f"🐵 Баланс: **{format_monkeys(total)}**"
                )
            else:
                self.status = (
                    "# ❌ Проигрыш!\n"
                    "Эмодзи не совпали.\n"
                    f"Выпало: {final_slots[0]} {final_slots[1]} {final_slots[2]}\n"
                    "Билеты выпадают в мусоре: `!собрать мусор`."
                )
            self._build()
            try:
                await interaction.response.edit_message(view=self)
            except discord.HTTPException:
                if self.message is not None:
                    try:
                        await self.message.edit(view=self)
                    except discord.HTTPException:
                        pass
            return
        self._build()
        try:
            await interaction.response.edit_message(view=self)
        except discord.HTTPException:
            pass


async def say_ticket(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    count = int(progress_get(ctx.guild.id, ctx.author.id).get("tickets", 0) or 0)
    embed = image_embed("bilet", color=discord.Color.gold())
    embed.title = "🎟️ Твои лотерейные билеты"
    if count <= 0:
        embed.description = (
            "У тебя нет лотерейных билетов.\n"
            "🧹 Собирай мусор: `!собрать мусор` — там с шансом **40%** найдётся лотерейный билет! 🎫"
        )
    else:
        embed.description = (
            f"🎫 У тебя **{format_tickets(count)}**.\n\n"
            "👉 Чтобы открыть билет, напиши `!билет открыть` — откроются 3 кнопки. "
            "Совпадут 3 эмодзи — получишь приз до **5 000 обезьянок**! 🎁"
        )
    await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())


async def say_open_ticket(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    count = int(progress_get(ctx.guild.id, ctx.author.id).get("tickets", 0) or 0)
    if count <= 0:
        await ctx.reply(
            "🎟️ У тебя нет лотерейных билетов — собирай мусор: `!собрать мусор` (шанс найти билет 40%).",
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    left = progress_add(ctx.guild.id, ctx.author.id, "tickets", -1)
    view = TicketView(ctx.guild, ctx.author, tickets_left=left)
    try:
        message = await ctx.reply(view=view, allowed_mentions=discord.AllowedMentions.none())
    except discord.HTTPException:
        progress_add(ctx.guild.id, ctx.author.id, "tickets", 1)
        log.exception("Не удалось отправить лотерейный билет")
        return
    view.message = message


# ===================== ВЫДАЧА ЛОТЕРЕЙНЫХ БИЛЕТОВ С САЙТА =====================

TICKET_GRANTS_PATH = os.getenv("TICKET_GRANTS_PATH", "ticket_grants.json").strip() or "ticket_grants.json"
SITE_FILE_ETAGS: dict[str, str] = {}


async def _get_site_file_cached(path: str) -> tuple[str | None, str | None, bool]:
    """GET файла заявки с ETag: неизменённые файлы не скачиваются и не парсятся заново."""
    etag = SITE_FILE_ETAGS.get(path)
    text, sha, new_etag, not_modified = await bot.store.get_file(path, etag)
    if not_modified:
        return None, None, True
    if new_etag:
        SITE_FILE_ETAGS[path] = new_etag
    else:
        SITE_FILE_ETAGS.pop(path, None)
    return text, sha, False


def _grant_channel(guild: discord.Guild, channel_id: Any) -> discord.TextChannel | None:
    cid = _to_int(channel_id)
    if cid is not None:
        ch = guild.get_channel(cid)
        if isinstance(ch, discord.TextChannel):
            return ch
    for ch in getattr(guild, "text_channels", []) or []:
        if "основной" in (getattr(ch, "name", "") or "").lower():
            return ch
    system = getattr(guild, "system_channel", None)
    if isinstance(system, discord.TextChannel):
        return system
    channels = list(getattr(guild, "text_channels", []) or [])
    return channels[0] if channels else None


async def apply_ticket_grant(guild: Any, grant: dict[str, Any]) -> bool:
    """Выдаёт билеты по заявке с сайта и пишет сообщение в канал. Возвращает успех."""
    kind = str(grant.get("kind") or "").strip().lower()
    count = max(1, min(100, _to_int(grant.get("count")) or 1))
    channel = _grant_channel(guild, grant.get("channel_id"))
    if kind == "all":
        recipients = [m for m in getattr(guild, "members", []) or [] if not getattr(m, "bot", False)]
        if not recipients:
            return False
        for member in recipients:
            progress_add(guild.id, member.id, "tickets", count)
        if channel is not None:
            await channel.send(
                f"@everyone 🎟️ **Я выдал всем по {format_tickets(count)}!**\n"
                "Открыть: `!билет открыть` — совпадут 3 эмодзи, и получишь приз до 5 000 обезьянок!",
                allowed_mentions=discord.AllowedMentions(everyone=True),
            )
        return True
    if kind == "user":
        user_id = _to_int(grant.get("user_id"))
        if not user_id:
            return False
        member = guild.get_member(user_id)
        if member is None:
            fetch = getattr(guild, "fetch_member", None)
            if fetch is not None:
                try:
                    member = await fetch(user_id)
                except Exception:
                    member = None
        if member is None or getattr(member, "bot", False):
            return False
        progress_add(guild.id, member.id, "tickets", count)
        if channel is not None:
            await channel.send(
                f"🎟️ Я выдал {format_tickets(count)} {member.mention}!",
                allowed_mentions=discord.AllowedMentions(users=True),
            )
        return True
    return False


async def process_pending_ticket_grants() -> bool:
    if bot.store is None or not bot.is_ready():
        return False
    text, sha, not_modified = await _get_site_file_cached(TICKET_GRANTS_PATH)
    if not_modified or not text:
        return False
    try:
        data = json.loads(text)
    except json.JSONDecodeError:
        log.error("%s содержит некорректный JSON", TICKET_GRANTS_PATH)
        return False
    grants = data.get("grants") if isinstance(data, dict) else None
    if not isinstance(grants, list):
        return False
    changed = False
    for grant in grants:
        if not isinstance(grant, dict) or grant.get("status") != "pending":
            continue
        guild_id = _to_int(grant.get("guild_id"))
        guild = bot.get_guild(guild_id) if guild_id else None
        ok = False
        if guild is not None:
            try:
                ok = await apply_ticket_grant(guild, grant)
            except Exception:
                log.exception("Не удалось выдать билеты по заявке с сайта")
        grant["status"] = "done" if ok else "error"
        grant["processed_at"] = datetime.now(timezone.utc).isoformat(timespec="seconds")
        changed = True
    if changed:
        data["grants"] = grants[-50:]
        await bot.store.put_file(
            TICKET_GRANTS_PATH,
            json.dumps(data, ensure_ascii=False, indent=2) + "\n",
            "Выдача лотерейных билетов с сайта",
            sha,
        )
        SITE_FILE_ETAGS.pop(TICKET_GRANTS_PATH, None)
    return changed


@tasks.loop(seconds=5)
async def ticket_grants_loop() -> None:
    try:
        await process_pending_ticket_grants()
    except Exception:
        log.exception("Ошибка проверки выдач лотерейных билетов")


# ===================== ОПОВЕЩЕНИЯ С САЙТА =====================

ANNOUNCEMENTS_PATH = os.getenv("ANNOUNCEMENTS_PATH", "announcements.json").strip() or "announcements.json"
ANNOUNCEMENTS_SENT: set[str] = set()


def _announce_channel(guild: Any, channel_id: Any) -> Any:
    """Канал для оповещения: выбранный на сайте или основной чат, если не выбран."""
    cid = _to_int(channel_id)
    if cid is not None:
        ch = guild.get_channel(cid)
        return ch if isinstance(ch, discord.TextChannel) else None
    return _grant_channel(guild, None)


def _announce_color(raw: Any) -> int:
    text = str(raw or "").strip().lstrip("#")
    if re.fullmatch(r"[0-9a-fA-F]{6}", text):
        return int(text, 16)
    return 0x5865F2


async def apply_announcement(guild: Any, item: dict[str, Any]) -> str | None:
    """Отправляет оповещение от имени бота. Возвращает текст ошибки или None при успехе."""
    channel = _announce_channel(guild, item.get("channel_id"))
    if channel is None:
        return "канал не найден"
    title = str(item.get("title") or "").strip()[:256]
    text = str(item.get("text") or "").strip()[:4000]
    if not title and not text:
        return "пустое сообщение"
    mention_everyone = bool(item.get("mention_everyone"))
    embed = discord.Embed(
        color=discord.Color(_announce_color(item.get("color"))),
        timestamp=datetime.now(timezone.utc),
    )
    if title:
        embed.title = title
    if text:
        embed.description = text
    embed.set_footer(text="ZV-DS · оповещение")
    try:
        await channel.send(
            content="@everyone" if mention_everyone else None,
            embed=embed,
            allowed_mentions=(
                discord.AllowedMentions(everyone=True, users=False, roles=False)
                if mention_everyone
                else discord.AllowedMentions.none()
            ),
        )
    except discord.Forbidden:
        return "нет прав писать в канал"
    except discord.HTTPException:
        log.exception("Не удалось отправить оповещение в канал %s", getattr(channel, "id", "?"))
        return "ошибка Discord"
    return None


async def process_pending_announcements() -> bool:
    if bot.store is None or not bot.is_ready():
        return False
    text, sha, not_modified = await _get_site_file_cached(ANNOUNCEMENTS_PATH)
    if not_modified or not text:
        return False
    try:
        data = json.loads(text)
    except json.JSONDecodeError:
        log.error("%s содержит некорректный JSON", ANNOUNCEMENTS_PATH)
        return False
    items = data.get("announcements") if isinstance(data, dict) else None
    if not isinstance(items, list):
        return False
    changed = False
    for item in items:
        if not isinstance(item, dict) or item.get("status") != "pending":
            continue
        key = str(item.get("id") or "")
        if key and key in ANNOUNCEMENTS_SENT:
            # Сообщение уже отправлено, но статус не сохранился (например, конфликт файла) —
            # не отправляем повторно, просто помечаем выполненным.
            item["status"] = "done"
            item["processed_at"] = datetime.now(timezone.utc).isoformat(timespec="seconds")
            changed = True
            continue
        guild_id = _to_int(item.get("guild_id"))
        guild = bot.get_guild(guild_id) if guild_id else None
        error = "сервер не найден"
        if guild is not None:
            try:
                error = await apply_announcement(guild, item)
            except Exception:
                log.exception("Не удалось отправить оповещение по заявке с сайта")
                error = "внутренняя ошибка"
        if error is None and key:
            ANNOUNCEMENTS_SENT.add(key)
            if len(ANNOUNCEMENTS_SENT) > 500:
                ANNOUNCEMENTS_SENT.clear()
        item["status"] = "error" if error else "done"
        if error:
            item["error"] = error
        else:
            item.pop("error", None)
        item["processed_at"] = datetime.now(timezone.utc).isoformat(timespec="seconds")
        changed = True
    if changed:
        data["announcements"] = items[-50:]
        ok = await bot.store.put_file(
            ANNOUNCEMENTS_PATH,
            json.dumps(data, ensure_ascii=False, indent=2) + "\n",
            "Отправка оповещения с сайта",
            sha,
        )
        if not ok:
            log.warning("Не удалось сохранить статусы оповещений в %s (конфликт SHA)", ANNOUNCEMENTS_PATH)
        SITE_FILE_ETAGS.pop(ANNOUNCEMENTS_PATH, None)
    return changed


@tasks.loop(seconds=5)
async def announcements_loop() -> None:
    try:
        await process_pending_announcements()
    except Exception:
        log.exception("Ошибка проверки оповещений с сайта")


# ===================== ПОДАРКИ С САЙТА =====================

GIFTS_PATH = os.getenv("GIFTS_PATH", "gifts.json").strip() or "gifts.json"
GIFTS_DONE_IDS: set[str] = set()


async def process_pending_gifts() -> bool:
    """Обрабатывает заявки на подарки и новогодний подарок из gifts.json."""
    if bot.store is None or not bot.is_ready():
        return False
    text, sha, not_modified = await _get_site_file_cached(GIFTS_PATH)
    if not_modified or not text:
        return False
    try:
        data = json.loads(text)
    except json.JSONDecodeError:
        log.error("%s содержит некорректный JSON", GIFTS_PATH)
        return False
    gifts = data.get("gifts") if isinstance(data, dict) else None
    if not isinstance(gifts, list):
        return False
    changed = False
    for item in gifts:
        if not isinstance(item, dict) or item.get("status") != "pending":
            continue
        key = str(item.get("id") or "")
        if key and key in GIFTS_DONE_IDS:
            item["status"] = "done"
            item["processed_at"] = datetime.now(timezone.utc).isoformat(timespec="seconds")
            changed = True
            continue
        guild_id = _to_int(item.get("guild_id"))
        guild = bot.get_guild(guild_id) if guild_id else None
        ok = False
        message = "сервер не найден"
        if guild is not None:
            try:
                if str(item.get("type") or "") == "new_year_all":
                    ok, message = await apply_new_year_gift(guild, item)
                else:
                    ok, message = await apply_site_gift(guild, item)
            except Exception:
                log.exception("Не удалось обработать подарок с сайта")
                ok, message = False, "внутренняя ошибка"
        item["status"] = "done" if ok else "error"
        if message:
            item["result"] = str(message)[:300]
        item["processed_at"] = datetime.now(timezone.utc).isoformat(timespec="seconds")
        if ok and key:
            GIFTS_DONE_IDS.add(key)
            if len(GIFTS_DONE_IDS) > 500:
                GIFTS_DONE_IDS.clear()
                GIFTS_DONE_IDS.add(key)
        changed = True
    if changed:
        data["gifts"] = gifts[-100:]
        saved = await bot.store.put_file(
            GIFTS_PATH,
            json.dumps(data, ensure_ascii=False, indent=2) + "\n",
            "Обработка подарков с сайта",
            sha,
        )
        if not saved:
            log.warning("Не удалось сохранить статусы подарков в %s (конфликт SHA)", GIFTS_PATH)
        SITE_FILE_ETAGS.pop(GIFTS_PATH, None)
    return changed


# ===================== ОБЪЕДИНЁННЫЕ ФОНОВЫЕ ЦИКЛЫ (меньше задач и пробуждений) =====================

async def _persist_balances_step() -> None:
    global BALANCES_DIRTY
    if not BALANCES_LOADED:
        if REMOTE:
            await load_balances_remote()
        return
    if BALANCES_DIRTY:
        if REMOTE:
            await save_balances_remote()
        elif save_local_balances():
            BALANCES_DIRTY = False
    elif REMOTE:
        await refresh_balances_remote()


async def _persist_progress_step() -> None:
    global PROGRESS_DIRTY
    if not PROGRESS_LOADED:
        if REMOTE:
            await load_progress_remote()
        return
    if PROGRESS_DIRTY:
        if REMOTE:
            await save_progress_remote()
        elif save_local_progress():
            PROGRESS_DIRTY = False


async def _persist_cooldowns_step() -> None:
    global COOLDOWNS_DIRTY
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


async def _persist_businesses_step() -> None:
    global BUSINESSES_DIRTY
    if not BUSINESSES_LOADED:
        if REMOTE:
            await load_businesses_remote()
        return
    if BUSINESSES_DIRTY:
        if REMOTE:
            await save_businesses_remote()
        elif save_local_businesses():
            BUSINESSES_DIRTY = False


@tasks.loop(seconds=BALANCES_SAVE_SECONDS)
async def persist_loop() -> None:
    """Один цикл сохранения вместо четырёх: балансы, прогресс, кулдауны и бизнесы."""
    for step, label in (
        (_persist_balances_step, "балансов"),
        (_persist_progress_step, "прогресса"),
        (_persist_cooldowns_step, "кулдаунов"),
        (_persist_businesses_step, "бизнесов"),
    ):
        try:
            await step()
        except Exception:
            log.exception("Ошибка сохранения %s", label)


@tasks.loop(seconds=5)
async def site_tasks_loop() -> None:
    """Один цикл проверки заявок с сайта: билеты, оповещения и подарки."""
    for step, label in (
        (process_pending_ticket_grants, "выдач лотерейных билетов"),
        (process_pending_announcements, "оповещений"),
        (process_pending_gifts, "подарков с сайта"),
    ):
        try:
            await step()
        except Exception:
            log.exception("Ошибка проверки %s", label)


_MAIN_GUILD_SCOPED_COMMANDS: tuple[Any, ...] | None = None


def copy_main_guild_commands_to(guild: discord.Guild) -> None:
    """Дублирует guild-команды основного сервера (могг, билеты, бизнес) на другой сервер.

    Нужно для тестовых серверов: глобальные команды и так доступны везде,
    а эти команды зарегистрированы только на основном сервере из-за лимита Discord.
    """
    global _MAIN_GUILD_SCOPED_COMMANDS
    if getattr(guild, "id", None) == MAIN_GUILD_ID:
        return
    if getattr(guild, "id", None) not in ALLOWED_GUILD_IDS:
        return
    if _MAIN_GUILD_SCOPED_COMMANDS is None:
        _MAIN_GUILD_SCOPED_COMMANDS = tuple(bot.tree.get_commands(guild=MAIN_GUILD))
    existing = {cmd.name for cmd in bot.tree.get_commands(guild=guild)}
    for cmd in _MAIN_GUILD_SCOPED_COMMANDS:
        if cmd.name in existing:
            continue
        try:
            bot.tree.add_command(cmd, guild=guild, override=True)
        except Exception:
            log.exception("Не удалось добавить команду %s на сервер %s", getattr(cmd, "name", "?"), guild.id)


@bot.hybrid_command(name="билет", description="Показать, сколько у тебя лотерейных билетов")
@app_commands.guilds(MAIN_GUILD)
async def bilet_cmd(ctx: commands.Context) -> None:
    await say_ticket(ctx)


@bot.hybrid_command(name="билеты", description="Показать, сколько у тебя лотерейных билетов")
@app_commands.guilds(MAIN_GUILD)
async def bilety_cmd(ctx: commands.Context) -> None:
    await say_ticket(ctx)


@bot.hybrid_command(name="билет-открыть", description="Открыть лотерейный билет (3 кнопки, приз до 5000 обезьянок)")
@app_commands.guilds(MAIN_GUILD)
async def bilet_open_cmd(ctx: commands.Context) -> None:
    await say_open_ticket(ctx)


# ===================== СЛУЧАЙНЫЕ ОТВЕТЫ В ЧАТ =====================

RANDOM_CHAT_REPLY_CHANCE = 0.03

EVERYONE_PING_PHRASES: tuple[str, ...] = (
    "Я тут",
    "Чё надо?",
    "Чё надо",
    "Пошёл нахуй",
    "Отъебись",
    "Ну чё тебе?",
    "Я здесь",
    "Звал?",
    "Чего орёшь?",
    "Не тегай меня",
    "Опять пинг?",
    "Тебе чё, скучно?",
    "Я тут, чё хотел?",
    "Да что такое?",
    "Хватит пинговать",
    "Я на месте",
    "Слушаю",
    "Ну?",
    "Чё?",
    "Тегай кого-нибудь другого",
    "Меня не трогай",
    "Тише, уши болят",
    "Кто меня звал?",
    "Чё за шум?",
    "По делу или просто так?",
    "Отстань, я занят",
    "Ну и чё надо?",
    "Не пингуй — и я не буду",
    "Я тут, но не для тебя",
    "Ещё раз пингнёшь — получишь",
)

RANDOM_CHAT_PHRASES: tuple[str, ...] = (
    "Ага, понял",
    "Понял, принял",
    "Записал",
    "Учту",
    "Согласен",
    "Полностью согласен",
    "Твоя правда",
    "Как скажешь",
    "Ну ладно",
    "Ладно, уговорил",
    "Хорошо, убедил",
    "Пусть будет так",
    "Пускай",
    "Ок",
    "Окей",
    "Понятно",
    "Ясно-понятно",
    "Всё ясно",
    "Дошло",
    "Можно и так",
    "Ага, конечно",
    "Верю-верю",
    "Да-да, поверил",
    "Ну-ну",
    "Расскажи это кому-нибудь другому",
    "Сказки",
    "Смешно, но нет",
    "Не смешно",
    "Ха-ха, очень смешно",
    "Продолжай",
    "И что дальше?",
    "Ну и что?",
    "И чё?",
    "Чё-то новенькое",
    "Старая песня",
    "Опять ты?",
    "О, снова ты",
    "Ну ты и выдал",
    "Ну и ну",
    "Вот это поворот",
    "Ого",
    "Вау",
    "Ничего себе",
    "Нихрена себе",
    "Да ну нафиг",
    "Быть не может",
    "Поверить не могу",
    "Я аж поперхнулся",
    "Ну ты даёшь",
    "Красавчик",
    "Молодец",
    "Гений",
    "Ну ты голова",
    "Умник",
    "Остроумно",
    "Петросян отдыхает",
    "Юмор уровня бог",
    "Я посмеялся, честно",
    "Смешно, я оценил",
    "Ор",
    "Жиза",
    "Жиза, брат",
    "База",
    "База сказана",
    "Реально",
    "Внатуре",
    "Именно",
    "В точку",
    "Точно",
    "Согласен на все сто",
    "Подписываюсь",
    "Под каждым словом",
    "Плюс",
    "Плюсую",
    "Лайк",
    "Респект",
    "Уважение",
    "Красиво сказано",
    "Мудро",
    "Философия",
    "Серьёзно?",
    "Ты серьёзно?",
    "Да ладно?",
    "Не может быть",
    "Шок",
    "Я в шоке",
    "Вот это да",
    "Ничего не понял, но интересно",
    "Я не понял ни слова",
    "Что ты несёшь?",
    "Переведи",
    "На русском можно?",
    "Чё за бред?",
    "Бред, но смелый",
    "Оригинально",
    "Необычно",
    "Интересный подход",
    "Хм, интересно",
    "Любопытно",
    "Любопытно, но нет",
    "Бывает",
    "И такое бывает",
    "Жизнь боль",
    "Такие дела",
    "Дела...",
    "Ну дела",
    "Вот так вот",
    "Мда...",
    "Эх...",
    "Ох...",
    "Ух...",
    "Печально",
    "Грустно",
    "Сочувствую",
    "Мои соболезнования",
    "Держись",
    "Ты держись там",
    "Крепись",
    "Всё будет хорошо",
    "Прорвёмся",
    "Не переживай",
    "Не парься",
    "Забей",
    "Забудь",
    "Плюнь",
    "Выдохни",
    "Остынь",
    "Тише-тише",
    "Спокойно",
    "Без паники",
    "Расслабься",
    "Хватит ныть",
    "Не ной",
    "Нытьё отменяется",
    "Соберись",
    "Возьми себя в руки",
    "Ты сможешь",
    "У тебя получится",
    "Верю в тебя",
    "Молодец, продолжай",
    "Так держать",
    "Не сдавайся",
    "Ещё попытка",
    "В следующий раз получится",
    "Повезёт в другой раз",
    "Не судьба",
    "Значит, не судьба",
    "Не в этот раз",
    "Всё к лучшему",
    "Что ни делается, всё к лучшему",
    "Ну и ладно",
    "И пофиг",
    "Да и пофиг",
    "Мне всё равно",
    "Мне без разницы",
    "Как хочешь",
    "Дело твоё",
    "Твоё дело",
    "Твоя жизнь",
    "Тебе виднее",
    "Вам виднее",
    "Смотри сам",
    "Решай сам",
    "Думай сам",
    "Ну думай",
    "А я откуда знаю?",
    "Откуда мне знать?",
    "Понятия не имею",
    "Без понятия",
    "Понятия не имею, о чём ты",
    "Спроси у гугла",
    "Загугли",
    "Это к гадалке",
    "Я не экстрасенс",
    "Я не волшебник",
    "Я бот, а не оракул",
    "Я всего лишь бот",
    "Не ко мне вопрос",
    "Вопрос не по адресу",
    "Спроси кого-нибудь другого",
    "Интересный вопрос",
    "Хороший вопрос",
    "Сложный вопрос",
    "Философский вопрос",
    "А хрен его знает",
    "Чёрт его разберёт",
    "Кто его знает",
    "Да кто ж его знает",
    "Загадка",
    "Тайна, покрытая мраком",
    "Думаю, да",
    "Думаю, нет",
    "Скорее да",
    "Скорее нет",
    "Возможно",
    "Вполне вероятно",
    "Маловероятно",
    "Наверное",
    "Наверное, да",
    "Наверное, нет",
    "Может быть",
    "Всякое бывает",
    "Пятьдесят на пятьдесят",
    "Как повезёт",
    "Как карта ляжет",
    "Поживём — увидим",
    "Время покажет",
    "Посмотрим",
    "Поглядим",
    "Ещё посмотрим",
    "Ну это ты загнул",
    "Загнул, конечно",
    "Размечтался",
    "Мечтать не вредно",
    "Малыш, это фантастика",
    "Фантазёр",
    "Размечтался, ага",
    "Ага, размечтался",
    "Ты это брось",
    "Брось",
    "Да ну тебя",
    "Ой, всё",
    "Всё с тобой ясно",
    "Всё понятно с тобой",
    "Диагноз ясен",
    "Клиника",
    "Тяжёлый случай",
    "Случай запущенный",
    "Безнадёжно",
    "Безнадёжно, но смело",
    "Ты в своём репертуаре",
    "Опять за старое",
    "Стабильность — признак мастерства",
    "Верен себе",
    "Ты не меняешься",
    "Классика жанра",
    "Классика",
    "Это уже было",
    "Мы это уже проходили",
    "Дежавю",
    "Где-то я это уже видел",
    "Знакомая история",
    "Знакомая песня",
    "Старо как мир",
    "Вечная классика",
    "И это ты называешь новостью?",
    "Новости из прошлого",
    "Сенсация, блин",
    "Прямо тайна века",
    "Открытие года",
    "Ну ты открыл Америку",
    "Америку открыл",
    "Капитан Очевидность",
    "Кэп, ты?",
    "Спасибо, кэп",
    "Спасибо за информацию",
    "Очень ценная информация",
    "Буду иметь в виду",
    "Приму к сведению",
    "Запишу в блокнотик",
    "Запомню",
    "Век живи — век учись",
    "Учиться никогда не поздно",
    "Наука",
    "Научный факт",
    "Доказано",
    "Британские учёные подтверждают",
    "Статистика знает всё",
    "По статистике",
    "Ага, так тебе и поверили",
    "Кто тебе сказал?",
    "С чего ты взял?",
    "Откуда дровишки?",
    "Инфа сотка?",
    "Сомневаюсь",
    "Сильно сомневаюсь",
    "Сомнительно",
    "Очень сомнительно",
    "Что-то тут нечисто",
    "Ну-ка, ну-ка",
    "Так-так-так",
    "Ага, попался",
    "Попался!",
    "Спалился",
    "Палишься",
    "Свидетели не дадут соврать",
    "Я всё видел",
    "Я всё записал",
    "Камеры всё записали",
    "Скриншот уже сделан",
    "Скриньте это",
    "Это в мемы",
    "В цитаты",
    "В историю",
    "В учебники",
    "Гениально, но нет",
    "Гениально, но опасно",
    "Талант",
    "Талантище",
    "Оратор",
    "Ну ты и оратор",
    "Речь толкаешь",
    "Слова, слова, слова",
    "Пустые слова",
    "Красиво поёшь",
    "Соловей",
    "Пой, птичка, пой",
    "Продолжай, мне нравится",
    "Продолжай, я записываю",
    "Ещё раз, пожалуйста",
    "Повтори",
    "Не расслышал",
    "Что-что?",
    "Ась?",
    "Чего?",
    "А?",
    "Э?",
    "Что?",
    "Чё?",
    "Шта?",
    "Что за вопрос?",
    "Что за дела?",
    "Что тут происходит?",
    "Я пропустил что-то?",
    "Что я пропустил?",
    "О чём речь?",
    "О чём разговор?",
    "А что случилось?",
    "Что стряслось?",
    "Что происходит?",
    "Кто-нибудь объяснит?",
    "Мне кто-нибудь объяснит?",
    "Я один это вижу?",
    "Я один это читаю?",
    "Тут всё нормально?",
    "Тут кто-нибудь есть?",
    "Эй, народ",
    "Народ, вы тут?",
    "Тишина в чате",
    "Что-то притихли",
    "Все заняты?",
    "Живые есть?",
    "Чат жив?",
    "Ау",
    "Эхо",
    "Тут пусто",
    "Как в пустыне",
    "Скучно",
    "Что-то скучно стало",
    "Развеселите меня",
    "Ну и денёк",
    "Денёк сегодня весёлый",
    "С утра уже весело",
    "Пятница, что ли?",
    "Понедельник — день тяжёлый",
    "Утро добрым не бывает",
    "Кофе уже был?",
    "Пора спать",
    "Спать хочется",
    "Я бы поспал",
    "Перерыв",
    "Мне бы перерыв",
    "Отдохни",
    "Сделай паузу",
    "Выпей чаю",
    "Поешь",
    "Ты поел?",
    "Попей водички",
    "Разомнись",
    "Подыши воздухом",
    "Проветри голову",
    "Сходи погуляй",
    "Отвлекись",
    "Не сиди в телефоне",
    "Глаза береги",
    "Не забудь поесть",
    "Не забудь поспать",
    "Живи",
    "Радуйся жизни",
    "Всё будет",
    "Всё получится",
    "Всё наладится",
    "Всё идёт по плану",
    "Так и должно быть",
    "Это судьба",
    "Такова жизнь",
    "Се ля ви",
    "C'est la vie",
    "Ну вот и всё",
    "Вот и всё",
    "На этом всё",
    "Тема закрыта",
    "Вопросов больше нет",
    "Спасибо, до свидания",
    "До встречи",
    "Пока",
    "Давай",
    "Бывай",
    "Удачи",
    "Хорошего дня",
)


def pick_everyone_ping_phrase() -> str:
    return random.choice(EVERYONE_PING_PHRASES)


def pick_random_chat_phrase() -> str:
    return random.choice(RANDOM_CHAT_PHRASES)


def is_everyone_ping(message: discord.Message) -> bool:
    content = message.content or ""
    low = content.lower()
    return bool(getattr(message, "mention_everyone", False)) or "@everyone" in low or "@here" in low


async def maybe_chat_reply(message: discord.Message) -> None:
    """Иногда отвечает случайной фразой; на @everyone/@here отвечает всегда коротко."""
    if message.guild is None or getattr(message.author, "bot", False):
        return
    content = message.content or ""
    if not content.strip():
        return
    if content[:1] in UNKNOWN_COMMAND_PREFIXES:
        return
    if is_everyone_ping(message):
        phrase = pick_everyone_ping_phrase()
    elif random.random() < chance_get(message.guild.id, "chat_reply") / 100.0:
        phrase = pick_random_chat_phrase()
    else:
        return
    try:
        await message.reply(phrase, allowed_mentions=discord.AllowedMentions.none())
    except discord.HTTPException:
        log.debug("Не удалось ответить случайной фразой", exc_info=True)


# ===================== МАГАЗИН: ЛОВУНЫ, БУСТЫ И ПРАВА =====================

SHOP_CATEGORIES = ("lovuny", "boosts", "rights", "other")
SHOP_CAT_TITLES = {
    "lovuny": "🐾 Ловуны",
    "boosts": "⭐ Бусты",
    "rights": "🛡️ Права",
    "other": "📦 Прочее",
}

TICKET_SHOP_PRICE = 1000
BUBBLE_TEA_PRICE = 500
BUBBLE_TEA_REDUCTION_SECONDS = 600
BUBBLE_TEA_MIN_COOLDOWN_SECONDS = 600
SHOP_OTHER_ITEMS: tuple[dict[str, Any], ...] = (
    {
        "id": "ticket",
        "emoji": "🎟️",
        "name": "Лотерейный билет",
        "price": TICKET_SHOP_PRICE,
        "desc": "Билет для лотереи: 3 кнопки, приз до 5 000 обезьянок. Можно покупать сколько угодно.",
    },
    {
        "id": "bubble_tea",
        "emoji": "🧋",
        "name": "Бабл ти",
        "price": BUBBLE_TEA_PRICE,
        "desc": "Уменьшает все твои активные кулдауны команд с кулдауном от 10 минут на 10 минут. Можно покупать сколько угодно раз.",
    },
)
SHOP_OTHER_BY_ID = {item["id"]: item for item in SHOP_OTHER_ITEMS}


def buy_lottery_tickets(guild_id: int, user_id: int, quantity: int) -> tuple[bool, str]:
    quantity = int(quantity)
    if quantity < 1:
        return False, "Количество билетов должно быть целым числом от 1."
    cost = quantity * TICKET_SHOP_PRICE
    balance = balance_get(guild_id, user_id)
    if balance < cost:
        return False, (
            f"🐵 Недостаточно обезьянок: {format_tickets(quantity)} стоят **{format_monkeys(cost)}**, "
            f"а на счету **{format_monkeys(balance)}**."
        )
    balance_add(guild_id, user_id, -cost)
    total = progress_add(guild_id, user_id, "tickets", quantity)
    return True, (
        f"✅ Куплено **{format_tickets(quantity)}** за **{format_monkeys(cost)}**. "
        f"Теперь у тебя **{format_tickets(total)}**.\n"
        f"🐵 Баланс: **{format_monkeys(balance_get(guild_id, user_id))}**"
    )


def bubble_tea_affected_cooldowns(guild_id: int, user_id: int) -> list[tuple[tuple[int, int, str], str, float]]:
    """Активные кулдауны пользователя, у команд которых настроенный кулдаун >= 10 минут."""
    cfg = guild_config(guild_id)
    now = time.time()
    affected: list[tuple[tuple[int, int, str], str, float]] = []
    for (gid, uid, name), deadline in list(COMMAND_COOLDOWNS.items()):
        if gid != int(guild_id) or uid != int(user_id) or deadline <= now:
            continue
        configured = cooldown_get(cfg, name)
        if configured <= 0 and " " in name:
            # Подкоманды групп используют кулдаун группы (как в check_named_cooldown).
            configured = cooldown_get(cfg, name.split(" ", 1)[0])
        if configured >= BUBBLE_TEA_MIN_COOLDOWN_SECONDS:
            affected.append(((gid, uid, name), name, deadline))
    return affected


def buy_bubble_tea(guild_id: int, user_id: int) -> tuple[bool, str]:
    affected = bubble_tea_affected_cooldowns(guild_id, user_id)
    if not affected:
        return False, (
            "🧋 У тебя нет активных кулдаунов команд от 10 минут — Бабл ти сейчас не нужен, "
            "обезьянки не списаны."
        )
    balance = balance_get(guild_id, user_id)
    if balance < BUBBLE_TEA_PRICE:
        return False, (
            f"🐵 Недостаточно обезьянок: Бабл ти стоит **{format_monkeys(BUBBLE_TEA_PRICE)}**, "
            f"а на счету **{format_monkeys(balance)}**."
        )
    now = time.time()
    ended = 0
    for key, _name, deadline in affected:
        new_deadline = deadline - BUBBLE_TEA_REDUCTION_SECONDS
        if new_deadline <= now:
            COMMAND_COOLDOWNS.pop(key, None)
            ended += 1
        else:
            COMMAND_COOLDOWNS[key] = new_deadline
    balance_add(guild_id, user_id, -BUBBLE_TEA_PRICE)
    mark_cooldowns_dirty()
    tail = f" Полностью закончились: **{ended}**." if ended else ""
    return True, (
        f"✅ Куплен **🧋 Бабл ти** за **{format_monkeys(BUBBLE_TEA_PRICE)}** — "
        f"все кулдауны команд от 10 минут уменьшены на **10 минут** (затронуто: **{len(affected)}**).{tail}\n"
        f"🐵 Баланс: **{format_monkeys(balance_get(guild_id, user_id))}**"
    )


def format_price(amount: int) -> str:
    return f"{int(amount):,}".replace(",", " ") + " 🐵"


def _pct(value: float) -> str:
    return f"+{int(round(value * 100))}%"


def shop_stars(level: int) -> str:
    level = max(0, min(MAX_BOOST_STARS, int(level)))
    return "⭐" * level + "☆" * (MAX_BOOST_STARS - level)


def boost_bonus_value(item: dict[str, Any], level: int) -> float:
    if level <= 0:
        return 0.0
    return float(item["bonus"]) + (level - 1) * float(item["step"])


def boost_level(guild_id: int, user_id: int, boost_id: str) -> int:
    return int((progress_get(guild_id, user_id).get("boosts") or {}).get(boost_id, 0) or 0)


def boost_bonus_for(guild_id: int, user_id: int, boost_id: str) -> float:
    item = BOOST_BY_ID.get(boost_id)
    if item is None:
        return 0.0
    return boost_bonus_value(item, boost_level(guild_id, user_id, boost_id))


def boost_upgrade_price(item: dict[str, Any], level: int) -> int:
    return int(item["upgrade_base"]) + max(0, level - 1) * int(item["upgrade_step"])


def lovun_stars(level: int) -> str:
    level = max(0, min(MAX_LOVUN_STARS, int(level)))
    return "⭐" * level + "☆" * (MAX_LOVUN_STARS - level)


def lovun_income(item: dict[str, Any], stars: int = 1) -> int:
    return int(item["rate"]) * (2 if int(stars) >= MAX_LOVUN_STARS else 1)


def lovun_upgrade_price(item: dict[str, Any]) -> int:
    return int(item["price"]) // 2


def lovun_star_level(entry: dict[str, Any], lovun_id: str) -> int:
    stars = entry.get("lovun_stars") or {}
    return max(1, min(MAX_LOVUN_STARS, _to_int(stars.get(lovun_id)) or 1))


def catcher_rate(entry: dict[str, Any]) -> int:
    owned = entry.get("catchers") or []
    stars = entry.get("lovun_stars") or {}
    total = 0
    for cid in owned:
        item = LOVUN_BY_ID.get(cid)
        if item is None:
            continue
        level = max(1, min(MAX_LOVUN_STARS, _to_int(stars.get(cid)) or 1))
        total += lovun_income(item, level)
    return total


def catcher_accrue(guild_id: int, user_id: int, now: float | None = None) -> dict[str, Any]:
    entry = _progress_ensure(guild_id, user_id)
    rate = catcher_rate(entry)
    if rate <= 0:
        return entry
    current = time.time() if now is None else float(now)
    last = float(entry.get("catcher_last") or 0.0)
    if last <= 0:
        entry["catcher_last"] = current
        mark_progress_dirty()
    elif current > last:
        pending = float(entry.get("catcher_pending") or 0.0) + rate * (current - last) / 3600.0
        entry["catcher_pending"] = pending
        entry["catcher_last"] = current
        mark_progress_dirty()
    return entry


def buy_lovun(guild_id: int, user_id: int, lovun_id: str) -> tuple[bool, str]:
    item = LOVUN_BY_ID.get(lovun_id)
    if item is None:
        return False, "Такого ловуна нет."
    catcher_accrue(guild_id, user_id)
    entry = _progress_ensure(guild_id, user_id)
    if lovun_id in (entry.get("catchers") or []):
        return False, f"{item['emoji']} **{item['name']}** уже куплен — его можно улучшить в магазине."
    price = int(item["price"])
    balance = balance_get(guild_id, user_id)
    if balance < price:
        return False, (
            f"🐵 Недостаточно обезьянок: нужно **{format_monkeys(price)}**, "
            f"а на счету **{format_monkeys(balance)}**."
        )
    balance_add(guild_id, user_id, -price)
    entry["catchers"].append(lovun_id)
    entry.setdefault("lovun_stars", {})[lovun_id] = 1
    if not entry.get("catcher_last"):
        entry["catcher_last"] = time.time()
    mark_progress_dirty()
    return True, (
        f"✅ Куплен ловун **{item['name']}** — {lovun_stars(1)} (1/{MAX_LOVUN_STARS}), "
        f"приносит **{format_monkeys(int(item['rate']))} в час**! "
        f"Улучшение до {lovun_stars(MAX_LOVUN_STARS)} стоит **{format_monkeys(lovun_upgrade_price(item))}** — доход вырастет в 2 раза. "
        f"Суммарный доход: **{format_monkeys(catcher_rate(entry))} в час**."
    )


def upgrade_lovun(guild_id: int, user_id: int, lovun_id: str) -> tuple[bool, str]:
    item = LOVUN_BY_ID.get(lovun_id)
    if item is None:
        return False, "Такого ловуна нет."
    catcher_accrue(guild_id, user_id)
    entry = _progress_ensure(guild_id, user_id)
    if lovun_id not in (entry.get("catchers") or []):
        return False, f"Сначала купи ловуна {item['emoji']} **{item['name']}**."
    stars = entry.setdefault("lovun_stars", {})
    level = max(1, min(MAX_LOVUN_STARS, _to_int(stars.get(lovun_id)) or 1))
    if level >= MAX_LOVUN_STARS:
        return False, (
            f"{item['emoji']} **{item['name']}** уже улучшен до максимума "
            f"{lovun_stars(MAX_LOVUN_STARS)} ({MAX_LOVUN_STARS}/{MAX_LOVUN_STARS})."
        )
    price = lovun_upgrade_price(item)
    balance = balance_get(guild_id, user_id)
    if balance < price:
        return False, (
            f"🐵 Недостаточно обезьянок: нужно **{format_monkeys(price)}**, "
            f"а на счету **{format_monkeys(balance)}**."
        )
    balance_add(guild_id, user_id, -price)
    stars[lovun_id] = MAX_LOVUN_STARS
    mark_progress_dirty()
    return True, (
        f"✅ Улучшен ловун {item['emoji']} **{item['name']}** — {lovun_stars(MAX_LOVUN_STARS)} "
        f"({MAX_LOVUN_STARS}/{MAX_LOVUN_STARS}), доход вырос в 2 раза: "
        f"**{format_monkeys(lovun_income(item, MAX_LOVUN_STARS))} в час**! "
        f"Суммарный доход: **{format_monkeys(catcher_rate(entry))} в час**."
    )


def buy_or_upgrade_lovun(guild_id: int, user_id: int, lovun_id: str) -> tuple[bool, str]:
    entry = progress_get(guild_id, user_id)
    if lovun_id in (entry.get("catchers") or []):
        return upgrade_lovun(guild_id, user_id, lovun_id)
    return buy_lovun(guild_id, user_id, lovun_id)


def buy_or_upgrade_boost(guild_id: int, user_id: int, boost_id: str) -> tuple[bool, str]:
    item = BOOST_BY_ID.get(boost_id)
    if item is None:
        return False, "Такого буста нет."
    entry = _progress_ensure(guild_id, user_id)
    boosts = entry.setdefault("boosts", {})
    level = int(boosts.get(boost_id, 0) or 0)
    if level >= MAX_BOOST_STARS:
        return False, f"{item['emoji']} **{item['name']}** уже прокачан до максимума {shop_stars(MAX_BOOST_STARS)}."
    if level == 0:
        price = int(item["price"])
        action = "Куплен"
    else:
        price = boost_upgrade_price(item, level)
        action = "Улучшен"
    balance = balance_get(guild_id, user_id)
    if balance < price:
        return False, (
            f"🐵 Недостаточно обезьянок: нужно **{format_monkeys(price)}**, "
            f"а на счету **{format_monkeys(balance)}**."
        )
    balance_add(guild_id, user_id, -price)
    new_level = level + 1
    boosts[boost_id] = new_level
    mark_progress_dirty()
    bonus = boost_bonus_value(item, new_level)
    return True, (
        f"✅ {action} буст {item['emoji']} **{item['name']}** — {shop_stars(new_level)} "
        f"({new_level}/{MAX_BOOST_STARS}), твой бонус: **{_pct(bonus)}**!"
    )


def _norm_channel_name(value: Any) -> str:
    return "".join(ch for ch in str(value or "").lower() if ch.isalnum())


def _is_voice_like_channel(channel: Any) -> bool:
    if isinstance(channel, (discord.VoiceChannel, discord.StageChannel)):
        return True
    return getattr(channel, "type", None) in (discord.ChannelType.voice, discord.ChannelType.stage_voice)


def find_private_voice_channel(guild: Any) -> Any:
    """Ищет голосовой канал «Приват - 1» (в категории «Приватки» или где угодно по названию)."""
    target = _norm_channel_name("Приват - 1")
    fallback = None
    for channel in getattr(guild, "channels", []) or []:
        if _norm_channel_name(getattr(channel, "name", "")) != target:
            continue
        if _is_voice_like_channel(channel):
            return channel
        fallback = fallback or channel
    return fallback


SLOWMODE_ROLE_NAME = "(zv-ds-bot) / защита от медленного режима"


def find_slowmode_role(guild: Any) -> Any:
    """Находит роль для обхода медленного режима (по названию или по праву «Обход медленного режима»)."""
    roles = list(getattr(guild, "roles", []) or [])
    target = _norm_channel_name(SLOWMODE_ROLE_NAME)
    for role in roles:
        if _norm_channel_name(getattr(role, "name", "")) == target:
            return role
    for role in roles:
        if "защитаотмедленногорежима" in _norm_channel_name(getattr(role, "name", "")):
            return role
    for role in roles:
        perms = getattr(role, "permissions", None)
        if perms is not None and getattr(perms, "bypass_slowmode", False):
            return role
    return None


def _is_text_like_channel(channel: Any) -> bool:
    return getattr(channel, "type", None) in (
        discord.ChannelType.text, discord.ChannelType.news, discord.ChannelType.forum,
    )


async def cleanup_legacy_slowmode_overwrites(guild: Any, member: Any) -> None:
    """Убирает старые персональные права «Управление сообщениями» в текстовых каналах (выдавались прошлой версией)."""
    manage_value = int(discord.Permissions(manage_messages=True).value)
    for channel in getattr(guild, "channels", []) or []:
        if not _is_text_like_channel(channel):
            continue
        try:
            allow, deny = channel.overwrites_for(member).pair()
        except Exception:
            continue
        if int(allow.value) == manage_value and int(deny.value) == 0:
            try:
                await channel.set_permissions(
                    member,
                    overwrite=None,
                    reason="Старое право обхода медленного режима заменено ролью",
                )
            except (discord.Forbidden, discord.HTTPException):
                log.exception("Не удалось убрать старый overwrite в канале %s", getattr(channel, "id", "?"))


async def reconcile_purchased_rights() -> None:
    """При запуске догоняет права, купленные ранее: роль обхода медленного режима и доступ в «Приват - 1»."""
    for guild in list(bot.guilds):
        users = PROGRESS.get(str(guild.id)) or {}
        if not users:
            continue
        role = find_slowmode_role(guild)
        for uid_raw, entry in list(users.items()):
            if not isinstance(entry, dict):
                continue
            rights = entry.get("rights") or []
            if not rights:
                continue
            member = guild.get_member(_to_int(uid_raw) or 0)
            if member is None:
                continue
            if "slowmode" in rights:
                if role is not None and role not in (getattr(member, "roles", []) or []):
                    try:
                        await member.add_roles(role, reason="Право «Защита от медленного режима» (синхронизация при запуске)")
                    except (discord.Forbidden, discord.HTTPException):
                        log.exception("Не удалось выдать роль «защита от медленного режима» пользователю %s", uid_raw)
                await cleanup_legacy_slowmode_overwrites(guild, member)
            if "private_1" in rights:
                channel = find_private_voice_channel(guild)
                if channel is not None:
                    try:
                        ow = channel.overwrites_for(member)
                        if not (ow.view_channel and ow.connect):
                            await channel.set_permissions(
                                member, view_channel=True, connect=True,
                                reason="Право: доступ в голосовой канал «Приват - 1» (синхронизация при запуске)",
                            )
                    except (discord.Forbidden, discord.HTTPException):
                        log.exception("Не удалось выдать доступ в канал «Приват - 1» пользователю %s", uid_raw)


async def apply_right(guild: Any, member: Any, right_id: str) -> tuple[bool, str]:
    """Выдаёт купленное право в Discord. Возвращает (успех, текст ошибки)."""
    item = RIGHT_BY_ID.get(right_id)
    if item is None:
        return False, "Такого права нет."
    reason = f"Покупка права: {item['name']}"
    if right_id == "slowmode":
        role = find_slowmode_role(guild)
        if role is None:
            return False, (
                "На сервере не найдена роль «(zv-ds-bot) / защита от медленного режима» — "
                "право не выдано, обезьянки не списаны."
            )
        try:
            await member.add_roles(role, reason=reason)
        except (discord.Forbidden, discord.HTTPException):
            log.exception("Не удалось выдать роль «защита от медленного режима» пользователю %s", getattr(member, "id", "?"))
            return False, "Не удалось выдать роль «(zv-ds-bot) / защита от медленного режима». Обезьянки не списаны."
        return True, ""
    if right_id == "private_1":
        channel = find_private_voice_channel(guild)
        if channel is None:
            return False, "На сервере не найден голосовой канал «Приват - 1». Право не выдано, обезьянки не списаны."
        try:
            await channel.set_permissions(member, view_channel=True, connect=True, reason=reason)
        except (discord.Forbidden, discord.HTTPException):
            log.exception("Не удалось выдать доступ в голосовой канал «Приват - 1»")
            return False, "Не удалось выдать доступ в голосовой канал «Приват - 1». Обезьянки не списаны."
        return True, ""
    return False, "Это право пока не умеет выдаваться."


async def buy_right(guild: Any, member: Any, right_id: str) -> tuple[bool, str]:
    item = RIGHT_BY_ID.get(right_id)
    if item is None:
        return False, "Такого права нет."
    user_id = int(member.id)
    guild_id = int(guild.id)
    entry = _progress_ensure(guild_id, user_id)
    rights = entry.setdefault("rights", [])
    if right_id in rights:
        return False, f"{item['emoji']} **{item['name']}** уже куплено."
    price = int(item["price"])
    balance = balance_get(guild_id, user_id)
    if balance < price:
        return False, (
            f"🐵 Недостаточно обезьянок: нужно **{format_monkeys(price)}**, "
            f"а на счету **{format_monkeys(balance)}**."
        )
    ok, error_note = await apply_right(guild, member, right_id)
    if not ok:
        return False, error_note
    balance_add(guild_id, user_id, -price)
    rights.append(right_id)
    mark_progress_dirty()
    if right_id == "slowmode":
        return True, (
            f"✅ Куплено право {item['emoji']} **{item['name']}** — медленный режим в чатах "
            "больше на тебя не действует! 🛡️"
        )
    return True, (
        f"✅ Куплено право {item['emoji']} **{item['name']}** — бот выдал тебе доступ "
        "в голосовой канал «Приват - 1»! 🔑"
    )


GIFT_DEFAULT_SENDER = "Всевышняя глава"
NEW_YEAR_GIFT_MONKEYS = 3000
NEW_YEAR_GIFT_TICKETS = 5


def safe_member_name(member: Any) -> str:
    return discord.utils.escape_markdown(
        str(getattr(member, "display_name", None) or getattr(member, "name", None) or getattr(member, "id", "?"))
    )


def shop_gift_item_info(kind: str, item_id: str) -> dict[str, Any] | None:
    if kind == "lovun":
        return LOVUN_BY_ID.get(item_id)
    if kind == "boost":
        return BOOST_BY_ID.get(item_id)
    if kind == "right":
        return RIGHT_BY_ID.get(item_id)
    if kind == "other":
        return SHOP_OTHER_BY_ID.get(item_id)
    return None


def bubble_tea_capacity(guild_id: int, user_id: int) -> int:
    rows = bubble_tea_affected_cooldowns(guild_id, user_id)
    if not rows:
        return 0
    now = time.time()
    return max(
        max(1, math.ceil((deadline - now) / BUBBLE_TEA_REDUCTION_SECONDS))
        for _key, _name, deadline in rows
    )


def apply_bubble_tea_to_user(guild_id: int, user_id: int, times: int = 1) -> int:
    applied = 0
    for _ in range(max(1, int(times))):
        affected = bubble_tea_affected_cooldowns(guild_id, user_id)
        if not affected:
            break
        current = time.time()
        for key, _name, deadline in affected:
            new_deadline = deadline - BUBBLE_TEA_REDUCTION_SECONDS
            if new_deadline <= current:
                COMMAND_COOLDOWNS.pop(key, None)
            else:
                COMMAND_COOLDOWNS[key] = new_deadline
        applied += 1
    if applied:
        mark_cooldowns_dirty()
    return applied


def check_gift_recipient(
    guild_id: int,
    member: Any,
    kind: str,
    item_id: str,
    quantity: int = 1,
) -> tuple[bool, str]:
    if member is None:
        return False, "Участник не найден на сервере."
    if getattr(member, "bot", False):
        return False, "Ботам подарки не дарят."
    qty = int(quantity)
    if qty < 1:
        return False, "Количество должно быть целым числом от 1."
    name = safe_member_name(member)
    if kind in ("lovun", "boost", "right"):
        item = shop_gift_item_info(kind, item_id)
        if item is None:
            return False, "Такого товара нет."
        if kind == "lovun":
            entry = progress_get(guild_id, member.id)
            if item_id in (entry.get("catchers") or []):
                return False, (
                    f"У **{name}** уже есть ловун {item['emoji']} **{item['name']}** — подарить нельзя."
                )
        elif kind == "boost":
            level = boost_level(guild_id, member.id, item_id)
            if level > 0:
                return False, (
                    f"У **{name}** уже есть буст {item['emoji']} **{item['name']}** "
                    f"({shop_stars(level)}, уровень {level}) — подарить нельзя."
                )
        else:
            entry = progress_get(guild_id, member.id)
            if item_id in (entry.get("rights") or []):
                return False, (
                    f"У **{name}** уже есть право {item['emoji']} **{item['name']}** — подарить нельзя."
                )
        return True, ""
    if kind == "other":
        item = SHOP_OTHER_BY_ID.get(item_id)
        if item is None:
            return False, "Такого товара нет."
        if item_id == "bubble_tea":
            capacity = bubble_tea_capacity(guild_id, member.id)
            if capacity <= 0:
                return False, (
                    f"У **{name}** нет активных кулдаунов от 10 минут — Бабл ти подарить нельзя."
                )
            if qty > capacity:
                return False, (
                    f"У **{name}** можно применить максимум **{capacity}** Бабл ти — "
                    "не хватит активных кулдаунов от 10 минут."
                )
        return True, ""
    if kind == "monkeys":
        return True, ""
    return False, "Такой подарок недоступен."


async def apply_gift_to_recipient(
    guild: Any,
    member: Any,
    kind: str,
    item_id: str,
    quantity: int = 1,
) -> tuple[bool, str]:
    guild_id, uid = int(guild.id), int(member.id)
    qty = max(1, int(quantity))
    if kind == "lovun":
        item = LOVUN_BY_ID.get(item_id)
        if item is None:
            return False, "Такого ловуна нет."
        catcher_accrue(guild_id, uid)
        entry = _progress_ensure(guild_id, uid)
        if item_id in (entry.get("catchers") or []):
            return False, "У получателя уже есть этот ловун — подарок не отправлен."
        entry["catchers"].append(item_id)
        entry.setdefault("lovun_stars", {})[item_id] = 1
        if not entry.get("catcher_last"):
            entry["catcher_last"] = time.time()
        mark_progress_dirty()
        return True, (
            f"{item['emoji']} ловун **{item['name']}** — {lovun_stars(1)} "
            f"(1/{MAX_LOVUN_STARS}), приносит **{format_monkeys(int(item['rate']))} в час**"
        )
    if kind == "boost":
        item = BOOST_BY_ID.get(item_id)
        if item is None:
            return False, "Такого буста нет."
        entry = _progress_ensure(guild_id, uid)
        boosts = entry.setdefault("boosts", {})
        if int(boosts.get(item_id, 0) or 0) > 0:
            return False, "У получателя уже есть этот буст — подарок не отправлен."
        boosts[item_id] = 1
        mark_progress_dirty()
        return True, (
            f"{item['emoji']} буст **{item['name']}** — {shop_stars(1)} "
            f"(1/{MAX_BOOST_STARS}), бонус **{_pct(boost_bonus_value(item, 1))}**"
        )
    if kind == "right":
        item = RIGHT_BY_ID.get(item_id)
        if item is None:
            return False, "Такого права нет."
        entry = _progress_ensure(guild_id, uid)
        if item_id in (entry.get("rights") or []):
            return False, "У получателя уже есть это право — подарок не отправлен."
        ok, error = await apply_right(guild, member, item_id)
        if not ok:
            return False, error
        entry.setdefault("rights", []).append(item_id)
        mark_progress_dirty()
        return True, f"{item['emoji']} право **{item['name']}**"
    if kind == "other":
        item = SHOP_OTHER_BY_ID.get(item_id)
        if item is None:
            return False, "Такого товара нет."
        if item_id == "ticket":
            total = progress_add(guild_id, uid, "tickets", qty)
            return True, (
                f"🎟️ **{format_tickets(qty)}** "
                f"(теперь у получателя: **{format_tickets(total)}**)"
            )
        if item_id == "bubble_tea":
            if bubble_tea_capacity(guild_id, uid) < qty:
                return False, "У получателя недостаточно активных кулдаунов от 10 минут."
            applied = apply_bubble_tea_to_user(guild_id, uid, qty)
            if applied <= 0:
                return False, "У получателя нет активных кулдаунов от 10 минут."
            return True, (
                f"🧋 **Бабл ти ×{applied}** — все подходящие кулдауны уменьшены на "
                f"**{applied * 10} мин**"
            )
        return False, "Такого товара нет."
    if kind == "monkeys":
        new_balance = balance_add(guild_id, uid, qty)
        return True, (
            f"🐵 **{format_monkeys(qty)}** "
            f"(теперь у получателя: **{format_monkeys(new_balance)}**)"
        )
    return False, "Такой подарок недоступен."


async def resolve_guild_member(guild: Any, user_id: int) -> Any:
    member = guild.get_member(int(user_id)) if hasattr(guild, "get_member") else None
    if member is None:
        fetch = getattr(guild, "fetch_member", None)
        if fetch is not None:
            try:
                member = await fetch(int(user_id))
            except Exception:
                member = None
    return member


async def send_gift_dm(guild: Any, member: Any, sender_label: str, gift_text: str) -> bool:
    safe_sender = discord.utils.escape_markdown(str(sender_label or GIFT_DEFAULT_SENDER)[:80])
    text = (
        "🎁 **Вам подарок!**\n\n"
        f"**{safe_sender}** подарил(а) тебе:\n{gift_text}\n\n"
        f"🏠 Сервер: **{discord.utils.escape_markdown(str(getattr(guild, 'name', '')))}**\n"
        "🎉 Приятного пользования!"
    )
    try:
        await member.send(text, allowed_mentions=discord.AllowedMentions.none())
        return True
    except discord.Forbidden:
        log.warning("Не удалось отправить подарок в ЛС участнику %s (закрыты ЛС)", getattr(member, "id", "?"))
        return False
    except discord.HTTPException:
        log.exception("Ошибка отправки подарка в ЛС участнику %s", getattr(member, "id", "?"))
        return False


async def gift_shop_item(
    guild: Any,
    sender: Any,
    recipient_id: int,
    kind: str,
    item_id: str,
    quantity: int = 1,
) -> tuple[bool, str]:
    if kind not in ("lovun", "boost", "right", "other"):
        return False, "Такой подарок недоступен."
    item = shop_gift_item_info(kind, item_id)
    if item is None:
        return False, "Такого товара нет."
    qty = max(1, int(quantity)) if kind == "other" else 1
    member = await resolve_guild_member(guild, int(recipient_id))
    if member is None:
        return False, "Участник не найден на сервере."
    if int(getattr(member, "id", 0)) == int(getattr(sender, "id", 0)):
        return False, "Нельзя подарить подарок самому себе."
    ok, error = check_gift_recipient(guild.id, member, kind, item_id, qty)
    if not ok:
        return False, error
    total = int(item["price"]) * qty
    balance = balance_get(guild.id, sender.id)
    if balance < total:
        return False, (
            f"🐵 Недостаточно обезьянок: подарок стоит **{format_monkeys(total)}**, "
            f"а на счету **{format_monkeys(balance)}**."
        )
    ok, applied_text = await apply_gift_to_recipient(guild, member, kind, item_id, qty)
    if not ok:
        return False, applied_text
    balance_add(guild.id, sender.id, -total)
    sender_name = getattr(sender, "display_name", None) or getattr(sender, "name", None) or str(sender)
    dm_ok = await send_gift_dm(guild, member, sender_name, applied_text)
    note = (
        f"🎁 Подарок для **{safe_member_name(member)}** отправлен: {applied_text}\n"
        f"🐵 Баланс: **{format_monkeys(balance_get(guild.id, sender.id))}**"
    )
    if not dm_ok:
        note += "\n⚠️ Не удалось написать получателю в ЛС (возможно, у него закрыты ЛС)."
    return True, note


async def apply_site_gift(guild: Any, item: dict[str, Any]) -> tuple[bool, str]:
    recipient_id = _to_int(item.get("user_id") or item.get("recipient_id"))
    if not recipient_id:
        return False, "не выбран получатель"
    kind = str(item.get("item_kind") or item.get("kind") or "").strip().lower()
    item_id = str(item.get("item_id") or "").strip().lower()
    quantity = max(1, _to_int(item.get("quantity")) or 1)
    if kind in ("ticket", "tickets"):
        kind, item_id = "other", "ticket"
    elif kind == "bubble_tea":
        kind, item_id = "other", "bubble_tea"
    member = await resolve_guild_member(guild, recipient_id)
    if member is None or getattr(member, "bot", False):
        return False, "участник не найден на сервере"
    ok, error = check_gift_recipient(guild.id, member, kind, item_id, quantity)
    if not ok:
        return False, error
    ok, applied_text = await apply_gift_to_recipient(guild, member, kind, item_id, quantity)
    if not ok:
        return False, applied_text
    sender_label = str(item.get("sender") or GIFT_DEFAULT_SENDER).strip()[:80] or GIFT_DEFAULT_SENDER
    dm_ok = await send_gift_dm(guild, member, sender_label, applied_text)
    if not dm_ok:
        return True, "подарок выдан, но ЛС получателю не доставлено (закрыты ЛС)"
    return True, "подарок выдан, ЛС отправлено"


async def apply_new_year_gift(guild: Any, item: dict[str, Any]) -> tuple[bool, str]:
    channel = _announce_channel(guild, item.get("channel_id"))
    if channel is None:
        return False, "канал оповещений не найден"
    members = [m for m in getattr(guild, "members", []) or [] if not getattr(m, "bot", False)]
    if not members:
        return False, "на сервере нет участников"
    sender_label = str(item.get("sender") or GIFT_DEFAULT_SENDER).strip()[:80] or GIFT_DEFAULT_SENDER
    for member in members:
        balance_add(guild.id, member.id, NEW_YEAR_GIFT_MONKEYS)
        progress_add(guild.id, member.id, "tickets", NEW_YEAR_GIFT_TICKETS)
    removed = False
    for key in list(COMMAND_COOLDOWNS.keys()):
        if key[0] == int(guild.id):
            COMMAND_COOLDOWNS.pop(key, None)
            removed = True
    if removed:
        mark_cooldowns_dirty()
    safe_sender = discord.utils.escape_markdown(sender_label)
    text = (
        "@everyone\n"
        f"🎄 **Новогодний подарок от {safe_sender} — всем участникам!**\n\n"
        "🎁 Что в подарке:\n"
        f"• 🐵 **{format_monkeys(NEW_YEAR_GIFT_MONKEYS)}** каждому\n"
        f"• 🎟️ **{format_tickets(NEW_YEAR_GIFT_TICKETS)}** каждому\n"
        "• ⏳ **Обнуление всех кулдаунов** (если они были)\n\n"
        f"🎅 **{safe_sender}** подарил(а) этот подарок всем! С праздником! 🎁"
    )
    try:
        await channel.send(text, allowed_mentions=discord.AllowedMentions(everyone=True))
    except discord.Forbidden:
        return False, "нет прав писать в канал оповещений"
    except discord.HTTPException:
        log.exception("Не удалось отправить новогоднее оповещение в канал %s", getattr(channel, "id", "?"))
        return False, "ошибка отправки в канал оповещений"
    return True, f"подарок выдан всем ({len(members)} чел.)"


def shop_header_text(guild_id: int, user_id: int, category: str, note: str = "") -> str:
    if category == "lovuny":
        intro = (
            "🐾 **Ловуны** — звери и монстры, которые бегают и раз в час приносят обезьянок.\n"
            "• Покупаются один раз и применяются сразу — накопление начинается с нуля.\n"
            "• Все купленные ловуны **суммируются**: можно собрать сразу всех.\n"
            "• После покупки у ловуна **1 звезда из 2** ⭐☆ — его можно улучшить до ⭐⭐, и доход ловуна вырастет **в 2 раза**.\n"
            "• Улучшение стоит **половину** цены ловуна; кнопка улучшения — рядом с товаром.\n"
            "• Чтобы забрать накопленных обезьянок, напиши **`!ловун собрать`**.\n"
            "• Доход и список купленных: **`!ловун доход`**."
        )
    elif category == "other":
        intro = (
            "📦 **Прочее** — полезные товары, которые можно покупать повторно.\n"
            "• 🎟️ **Лотерейный билет** — **1 000 обезьянок** за штуку. Нажми «Купить» и укажи, сколько билетов нужно.\n"
            "• 🧋 **Бабл ти** — **500 обезьянок**. Сразу уменьшает все твои активные кулдауны команд с кулдауном от 10 минут на 10 минут.\n"
            "• Купить можно сколько угодно раз — количество ограничено только балансом."
        )
    elif category == "rights":
        intro = (
            "🛡️ **Права** — личные привилегии: бот выдаёт их именно тому, кто купил.\n"
            "• Право покупается один раз и действует постоянно.\n"
            "• Действует только на покупателя, другим участникам не выдаётся.\n"
            "• Купленные права отмечены ниже — ✅ куплено."
        )
    else:
        intro = (
            "⭐ **Бусты** — применяются сразу после покупки и работают всегда.\n"
            "• После покупки у буста **1 звезда из 5** ⭐☆☆☆☆ — его можно прокачивать до 5 звёзд.\n"
            "• Каждая звезда усиливает бонус; цена следующей прокачки — рядом с товаром.\n"
            "• Все активные бусты со статой: **`!бусты`**."
        )
    text = (
        f"## 🛒 Магазин · {SHOP_CAT_TITLES[category]}\n"
        f"{intro}\n\n"
        f"🐵 Твой баланс: **{format_monkeys(balance_get(guild_id, user_id))}**"
    )
    if note:
        text += f"\n\n{note}"
    return text


class ShopTicketModal(discord.ui.Modal):
    """Окно покупки лотерейных билетов: сколько штук купить."""

    def __init__(self, shop_view: "ShopView") -> None:
        super().__init__(title="Покупка лотерейных билетов")
        self.shop_view = shop_view
        self.quantity_input = discord.ui.TextInput(
            label="Сколько штук купить?",
            placeholder="Например: 5 (1 билет = 1 000 обезьянок)",
            default="1",
            min_length=1,
            max_length=9,
            required=True,
        )
        self.add_item(self.quantity_input)

    async def on_submit(self, interaction: discord.Interaction) -> None:
        if interaction.user.id != self.shop_view.user.id:
            try:
                await interaction.response.send_message(
                    "🛒 Это чужой магазин! Открой свой: `!магазин`.", ephemeral=True
                )
            except discord.HTTPException:
                pass
            return
        raw = str(self.quantity_input.value or "").strip().replace(" ", "")
        if not raw.isdigit() or int(raw) < 1:
            try:
                await interaction.response.send_message(
                    "🎟️ Введи целое число билетов от 1.", ephemeral=True
                )
            except discord.HTTPException:
                pass
            return
        ok, note = buy_lottery_tickets(self.shop_view.guild.id, self.shop_view.user.id, int(raw))
        if not ok:
            try:
                await interaction.response.send_message(
                    note, ephemeral=True, allowed_mentions=discord.AllowedMentions.none()
                )
            except discord.HTTPException:
                pass
            return
        new_view = ShopView(self.shop_view.guild, self.shop_view.user, "other", note=note)
        new_view.message = getattr(interaction, "message", None) or self.shop_view.message
        try:
            await interaction.response.edit_message(view=new_view)
        except discord.HTTPException:
            log.exception("Не удалось обновить магазин после покупки билетов")
            try:
                await interaction.followup.send(
                    note, ephemeral=True, allowed_mentions=discord.AllowedMentions.none()
                )
            except discord.HTTPException:
                pass


class ShopGiftQuantityModal(discord.ui.Modal):
    """Второй шаг подарка из «Прочего»: количество (в модалке только TextInput)."""

    def __init__(
        self,
        shop_view: "ShopView",
        kind: str,
        item_id: str,
        recipient_id: int,
        recipient_name: str = "",
    ) -> None:
        item = shop_gift_item_info(kind, item_id) or {"name": "подарок", "price": 0}
        super().__init__(title=f"Подарить · {item['name']}"[:45])
        self.shop_view = shop_view
        self.kind = kind
        self.item_id = item_id
        self.recipient_id = int(recipient_id)
        self.recipient_name = recipient_name
        price = int(item.get("price") or 0)
        self.quantity_input = discord.ui.TextInput(
            label="Сколько штук подарить?",
            placeholder=f"1 шт = {format_monkeys(price)}",
            default="1",
            min_length=1,
            max_length=9,
            required=True,
        )
        self.add_item(self.quantity_input)

    async def on_submit(self, interaction: discord.Interaction) -> None:
        if interaction.user.id != self.shop_view.user.id:
            try:
                await interaction.response.send_message(
                    "🛒 Это чужой магазин! Открой свой: `!магазин`.", ephemeral=True
                )
            except discord.HTTPException:
                pass
            return
        raw = str(self.quantity_input.value or "").strip().replace(" ", "")
        if not raw.isdigit() or int(raw) < 1:
            try:
                await interaction.response.send_message(
                    "🎁 Введи целое число штук от 1.", ephemeral=True
                )
            except discord.HTTPException:
                pass
            return
        ok, note = await gift_shop_item(
            self.shop_view.guild,
            self.shop_view.user,
            self.recipient_id,
            self.kind,
            self.item_id,
            int(raw),
        )
        if not ok:
            try:
                await interaction.response.send_message(
                    note, ephemeral=True, allowed_mentions=discord.AllowedMentions.none()
                )
            except discord.HTTPException:
                pass
            return
        try:
            await interaction.response.edit_message(
                content=note, view=None, allowed_mentions=discord.AllowedMentions.none()
            )
        except discord.HTTPException:
            log.exception("Не удалось обновить окно подарка после выдачи")
            try:
                await interaction.followup.send(
                    note, ephemeral=True, allowed_mentions=discord.AllowedMentions.none()
                )
            except discord.HTTPException:
                pass


class ShopGiftRecipientView(discord.ui.View):
    """Окно выбора получателя подарка (UserSelect в обычном View, не в модалке)."""

    def __init__(self, shop_view: "ShopView", kind: str, item_id: str) -> None:
        super().__init__(timeout=300)
        self.shop_view = shop_view
        self.kind = kind
        self.item_id = item_id
        self.user_select = discord.ui.UserSelect(
            placeholder="Кому подарить? Выбери участника сервера",
            min_values=1,
            max_values=1,
            required=True,
        )
        self.user_select.callback = self._on_select
        self.add_item(self.user_select)

    async def _on_select(self, interaction: discord.Interaction) -> None:
        if interaction.user.id != self.shop_view.user.id:
            try:
                await interaction.response.send_message(
                    "🛒 Это чужое окно подарка! Открой свой магазин: `!магазин`.", ephemeral=True
                )
            except discord.HTTPException:
                pass
            return
        values = list(getattr(self.user_select, "values", []) or [])
        if not values:
            try:
                await interaction.response.send_message(
                    "🎁 Выбери участника сервера из списка.", ephemeral=True
                )
            except discord.HTTPException:
                pass
            return
        target = values[0]
        recipient_id = int(getattr(target, "id", 0))
        recipient_name = str(getattr(target, "display_name", None) or getattr(target, "name", None) or "")
        if self.kind == "other":
            try:
                await interaction.response.send_modal(
                    ShopGiftQuantityModal(
                        self.shop_view, self.kind, self.item_id, recipient_id, recipient_name
                    )
                )
            except discord.HTTPException:
                log.exception("Не удалось открыть окно количества подарка")
            return
        ok, note = await gift_shop_item(
            self.shop_view.guild,
            self.shop_view.user,
            recipient_id,
            self.kind,
            self.item_id,
            1,
        )
        if not ok:
            try:
                await interaction.response.send_message(
                    note, ephemeral=True, allowed_mentions=discord.AllowedMentions.none()
                )
            except discord.HTTPException:
                pass
            return
        try:
            await interaction.response.edit_message(
                content=note, view=None, allowed_mentions=discord.AllowedMentions.none()
            )
        except discord.HTTPException:
            log.exception("Не удалось обновить окно выбора получателя после подарка")
            try:
                await interaction.followup.send(
                    note, ephemeral=True, allowed_mentions=discord.AllowedMentions.none()
                )
            except discord.HTTPException:
                pass


class ShopView(discord.ui.LayoutView):
    """Магазин на Components V2: покупка и подарок рядом с товаром."""

    def __init__(self, guild: discord.Guild, user: Any, category: str = "lovuny", note: str = "") -> None:
        super().__init__(timeout=900)
        self.guild = guild
        self.user = user
        self.category = category if category in SHOP_CATEGORIES else "lovuny"
        self.note = note
        self.message: Any = None
        self._build()

    def _build(self) -> None:
        uid = f"{int(time.time() * 1000) % 10_000_000}{random.randint(1000, 9999)}"
        accent = {
            "lovuny": discord.Color.gold(),
            "boosts": discord.Color.blurple(),
            "rights": discord.Color.green(),
            "other": discord.Color.teal(),
        }.get(self.category, discord.Color.blurple())
        container = discord.ui.Container(accent_colour=accent)
        container.add_item(discord.ui.TextDisplay(shop_header_text(self.guild.id, self.user.id, self.category, self.note)))
        cat_row = discord.ui.ActionRow()
        for cat_id, label in (
            ("lovuny", "🐾 Ловуны"),
            ("boosts", "⭐ Бусты"),
            ("rights", "🛡️ Права"),
            ("other", "📦 Прочее"),
        ):
            cat_button = discord.ui.Button(
                label=label,
                style=discord.ButtonStyle.primary if cat_id == self.category else discord.ButtonStyle.secondary,
                custom_id=f"shop:{uid}:cat:{cat_id}",
            )
            cat_button.callback = self._make_cat(cat_id)
            cat_row.add_item(cat_button)
        container.add_item(cat_row)
        entry = progress_get(self.guild.id, self.user.id)
        if self.category == "lovuny":
            owned = set(entry.get("catchers") or [])
            for item in LOVUN_ITEMS:
                is_owned = item["id"] in owned
                stars = lovun_star_level(entry, item["id"]) if is_owned else 0
                income = lovun_income(item, stars or 1)
                max_income = lovun_income(item, MAX_LOVUN_STARS)
                stars_hint = "" if stars >= MAX_LOVUN_STARS else f" · с ⭐⭐: **{format_monkeys(max_income)} в час**"
                container.add_item(discord.ui.Section(
                    discord.ui.TextDisplay(
                        f"### {item['emoji']} {item['name']}" + (" — ✅ куплен" if is_owned else "")
                        + f"\n{item['desc']}\n"
                        f"⭐ Звёзды: {lovun_stars(stars)} ({stars}/{MAX_LOVUN_STARS}) · "
                        f"⏱ Доход: **{format_monkeys(income)} в час**" + stars_hint
                    ),
                    accessory=discord.ui.Thumbnail(_image_url(item["image"]), description=item["name"]),
                ))
                if not is_owned:
                    stats_text = f"💰 Цена: **{format_monkeys(int(item['price']))}** · 📦 Статус: Не куплен"
                    buy_button = discord.ui.Button(
                        label=f"🛒 Купить · {format_price(int(item['price']))}",
                        style=discord.ButtonStyle.success,
                        custom_id=f"shop:{uid}:lovun:{item['id']}",
                    )
                    buy_button.callback = self._make_buy("lovun", item["id"])
                elif stars < MAX_LOVUN_STARS:
                    upgrade_price = lovun_upgrade_price(item)
                    stats_text = (
                        f"⭐ Звёзды: {lovun_stars(stars)} ({stars}/{MAX_LOVUN_STARS}) · "
                        f"✨ Доход: **{format_monkeys(income)} в час** · "
                        f"⬆️ Улучшение: **{format_monkeys(upgrade_price)}**"
                    )
                    buy_button = discord.ui.Button(
                        label=f"⬆️ Улучшить · {format_price(upgrade_price)}",
                        style=discord.ButtonStyle.primary,
                        custom_id=f"shop:{uid}:lovun:{item['id']}",
                    )
                    buy_button.callback = self._make_buy("lovun", item["id"])
                else:
                    stats_text = (
                        f"⭐ Звёзды: {lovun_stars(MAX_LOVUN_STARS)} ({MAX_LOVUN_STARS}/{MAX_LOVUN_STARS}) · "
                        f"✨ Доход: **{format_monkeys(income)} в час** · 🏆 Максимум"
                    )
                    buy_button = discord.ui.Button(
                        label=f"⭐ {item['name']} — максимум",
                        style=discord.ButtonStyle.secondary,
                        disabled=True,
                        custom_id=f"shop:{uid}:lovun:{item['id']}",
                    )
                self._add_item_actions(container, uid, "lovun", item["id"], stats_text, buy_button)
                container.add_item(discord.ui.Separator())
        elif self.category == "other":
            ticket_count = int(entry.get("tickets", 0) or 0)
            active_long = len(bubble_tea_affected_cooldowns(self.guild.id, self.user.id))
            for item in SHOP_OTHER_ITEMS:
                if item["id"] == "ticket":
                    status = f"🎫 У тебя сейчас: **{format_tickets(ticket_count)}**"
                    button_label = f"🛒 Купить · {format_price(int(item['price']))}"
                else:
                    status = f"⏱ Активных кулдаунов от 10 мин: **{active_long}**"
                    button_label = f"🛒 Купить · {format_price(int(item['price']))}"
                buy_button = discord.ui.Button(
                    label=button_label,
                    style=discord.ButtonStyle.success,
                    custom_id=f"shop:{uid}:other:{item['id']}",
                )
                buy_button.callback = self._make_buy("other", item["id"])
                self._add_item_actions(
                    container,
                    uid,
                    "other",
                    item["id"],
                    f"### {item['emoji']} {item['name']}\n"
                    f"{item['desc']}\n"
                    f"💰 Цена: **{format_monkeys(int(item['price']))}** · {status}",
                    buy_button,
                )
                container.add_item(discord.ui.Separator())
        elif self.category == "rights":
            owned_rights = set(entry.get("rights") or [])
            for item in RIGHT_ITEMS:
                is_owned = item["id"] in owned_rights
                desc = f"\n{item['desc']}" if item.get("desc") else ""
                container.add_item(discord.ui.Section(
                    discord.ui.TextDisplay(
                        f"### {item['emoji']} {item['name']}" + (" — ✅ куплено" if is_owned else "")
                        + desc
                    ),
                    accessory=discord.ui.Thumbnail(_image_url(item["image"]), description=item["name"]),
                ))
                if is_owned:
                    stats_text = f"📦 Статус: Куплено ✅ · 💰 Цена: **{format_monkeys(int(item['price']))}**"
                    buy_button = discord.ui.Button(
                        label=f"✅ {item['name']} — куплено",
                        style=discord.ButtonStyle.secondary,
                        disabled=True,
                        custom_id=f"shop:{uid}:right:{item['id']}",
                    )
                else:
                    stats_text = f"💰 Цена: **{format_monkeys(int(item['price']))}** · 📦 Статус: Не куплено"
                    buy_button = discord.ui.Button(
                        label=f"🛒 Купить · {format_price(int(item['price']))}",
                        style=discord.ButtonStyle.success,
                        custom_id=f"shop:{uid}:right:{item['id']}",
                    )
                    buy_button.callback = self._make_buy("right", item["id"])
                self._add_item_actions(container, uid, "right", item["id"], stats_text, buy_button)
                container.add_item(discord.ui.Separator())
        else:
            boosts = entry.get("boosts") or {}
            for item in BOOST_ITEMS:
                level = int(boosts.get(item["id"], 0) or 0)
                bonus = boost_bonus_value(item, level)
                container.add_item(discord.ui.Section(
                    discord.ui.TextDisplay(
                        f"### {item['emoji']} {item['name']}" + (" — ✅ куплен" if level else "")
                        + f"\n{item['desc']}\n"
                        f"+{int(round(float(item['bonus']) * 100))}% на 1★ и "
                        f"+{int(round(float(item['step']) * 100))}% за каждую следующую звезду."
                    ),
                    accessory=discord.ui.Thumbnail(_image_url(item["image"]), description=item["name"]),
                ))
                if level == 0:
                    stats_text = (
                        f"⭐ Звёзды: {shop_stars(0)} · ✨ Твой бонус: — · "
                        f"💰 Покупка: **{format_monkeys(int(item['price']))}**"
                    )
                    buy_button = discord.ui.Button(
                        label=f"🛒 Купить · {format_price(int(item['price']))}",
                        style=discord.ButtonStyle.success,
                        custom_id=f"shop:{uid}:boost:{item['id']}",
                    )
                    buy_button.callback = self._make_buy("boost", item["id"])
                elif level >= MAX_BOOST_STARS:
                    stats_text = (
                        f"⭐ Звёзды: {shop_stars(level)} ({level}/{MAX_BOOST_STARS}) · "
                        f"✨ Твой бонус: **{_pct(bonus)}** · 🏆 Максимум"
                    )
                    buy_button = discord.ui.Button(
                        label=f"⭐ {item['name']} — максимум",
                        style=discord.ButtonStyle.secondary,
                        disabled=True,
                        custom_id=f"shop:{uid}:boost:{item['id']}",
                    )
                else:
                    upgrade_price = boost_upgrade_price(item, level)
                    stats_text = (
                        f"⭐ Звёзды: {shop_stars(level)} ({level}/{MAX_BOOST_STARS}) · "
                        f"✨ Твой бонус: **{_pct(bonus)}** · ⬆️ Прокачка: **{format_monkeys(upgrade_price)}**"
                    )
                    buy_button = discord.ui.Button(
                        label=f"⬆️ Прокачать · {format_price(upgrade_price)}",
                        style=discord.ButtonStyle.primary,
                        custom_id=f"shop:{uid}:boost:{item['id']}",
                    )
                    buy_button.callback = self._make_buy("boost", item["id"])
                self._add_item_actions(container, uid, "boost", item["id"], stats_text, buy_button)
                container.add_item(discord.ui.Separator())
        container.add_item(discord.ui.TextDisplay(
            "-# Кнопка рядом с товаром — купить, улучшить или прокачать; кнопка 🎁 — подарить другому участнику. Открыть магазин заново: `!магазин`."
        ))
        self.add_item(container)

    def _add_item_actions(
        self,
        container: Any,
        uid: str,
        kind: str,
        item_id: str,
        stats_text: str,
        buy_button: discord.ui.Button,
    ) -> None:
        container.add_item(discord.ui.TextDisplay(stats_text))
        row = discord.ui.ActionRow()
        row.add_item(buy_button)
        gift_button = discord.ui.Button(
            label="🎁",
            style=discord.ButtonStyle.secondary,
            custom_id=f"shop:{uid}:gift:{kind}:{item_id}",
        )
        gift_button.callback = self._make_gift(kind, item_id)
        row.add_item(gift_button)
        container.add_item(row)

    async def _guard(self, interaction: discord.Interaction) -> bool:
        if interaction.user.id != self.user.id:
            try:
                await interaction.response.send_message(
                    "🛒 Это чужой магазин! Открой свой: `!магазин`.",
                    ephemeral=True,
                )
            except discord.HTTPException:
                pass
            return False
        return True

    def _make_cat(self, cat_id: str):
        async def callback(interaction: discord.Interaction) -> None:
            if not await self._guard(interaction):
                return
            new_view = ShopView(self.guild, self.user, cat_id)
            new_view.message = getattr(interaction, "message", None) or self.message
            await interaction.response.edit_message(view=new_view)
        return callback

    def _make_gift(self, kind: str, item_id: str):
        async def callback(interaction: discord.Interaction) -> None:
            if not await self._guard(interaction):
                return
            item = shop_gift_item_info(kind, item_id) or {"name": "подарок", "emoji": "🎁"}
            hint = (
                "Выбери получателя — после выбора укажешь количество."
                if kind == "other"
                else "Выбери получателя из списка сервера."
            )
            try:
                await interaction.response.send_message(
                    f"🎁 **Подарок: {item['emoji']} {item['name']}**\n{hint}",
                    view=ShopGiftRecipientView(self, kind, item_id),
                    ephemeral=True,
                    allowed_mentions=discord.AllowedMentions.none(),
                )
            except discord.HTTPException:
                log.exception("Не удалось открыть окно выбора получателя подарка")
        return callback

    def _make_buy(self, kind: str, item_id: str):
        async def callback(interaction: discord.Interaction) -> None:
            if not await self._guard(interaction):
                return
            if kind == "lovun":
                ok, note = buy_or_upgrade_lovun(self.guild.id, self.user.id, item_id)
            elif kind == "boost":
                ok, note = buy_or_upgrade_boost(self.guild.id, self.user.id, item_id)
            elif kind == "other":
                if item_id == "ticket":
                    await interaction.response.send_modal(ShopTicketModal(self))
                    return
                if item_id == "bubble_tea":
                    ok, note = buy_bubble_tea(self.guild.id, self.user.id)
                else:
                    ok, note = False, "Такого товара нет."
            else:
                member = self.guild.get_member(self.user.id) if hasattr(self.guild, "get_member") else None
                member = member or self.user
                ok, note = await buy_right(self.guild, member, item_id)
            if not ok:
                try:
                    await interaction.response.send_message(note, ephemeral=True, allowed_mentions=discord.AllowedMentions.none())
                except discord.HTTPException:
                    pass
                return
            new_view = ShopView(self.guild, self.user, self.category, note=note)
            new_view.message = getattr(interaction, "message", None) or self.message
            await interaction.response.edit_message(view=new_view)
        return callback


class ShopLaunchView(discord.ui.View):
    """Кнопка запуска магазина для текстовой команды: сам магазин откроется ephemeral-сообщением."""

    def __init__(self, guild: discord.Guild, user: Any, category: str = "lovuny") -> None:
        super().__init__(timeout=300)
        self.guild = guild
        self.user = user
        self.category = category
        button = discord.ui.Button(label="🛒 Открыть магазин", style=discord.ButtonStyle.success)
        button.callback = self._open
        self.add_item(button)

    async def _open(self, interaction: discord.Interaction) -> None:
        if interaction.user.id != self.user.id:
            try:
                await interaction.response.send_message(
                    "🛒 Это чужой магазин! Открой свой: `!магазин`.",
                    ephemeral=True,
                )
            except discord.HTTPException:
                pass
            return
        view = ShopView(self.guild, interaction.user, self.category)
        try:
            await interaction.response.send_message(
                view=view, ephemeral=True, allowed_mentions=discord.AllowedMentions.none()
            )
        except discord.HTTPException:
            log.exception("Не удалось открыть магазин")
            return
        prompt_message = getattr(interaction, "message", None)
        if prompt_message is not None:
            try:
                await prompt_message.delete()
            except (discord.Forbidden, discord.HTTPException):
                pass


async def say_shop(ctx: commands.Context, category_raw: str = "") -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    word = str(category_raw or "").strip().casefold()
    if word in ("бусты", "буст", "boosts", "boost"):
        category = "boosts"
    elif word in ("права", "право", "прав", "rights", "right"):
        category = "rights"
    elif word in ("прочее", "прочие", "другое", "other", "misc", "разное"):
        category = "other"
    else:
        category = "lovuny"
    view = ShopView(ctx.guild, ctx.author, category)
    if getattr(ctx, "interaction", None) is not None:
        # Слэш-команда: магазин виден только тому, кто его открыл
        try:
            message = await ctx.reply(view=view, ephemeral=True, allowed_mentions=discord.AllowedMentions.none())
        except discord.HTTPException:
            log.exception("Не удалось отправить магазин")
            return
        view.message = message
        return
    # Текстовая команда не умеет ephemeral-сообщения, поэтому открываем магазин по кнопке
    launch = ShopLaunchView(ctx.guild, ctx.author, category)
    try:
        message = await ctx.reply(
            "🛒 Магазин откроется **только для тебя** — нажми кнопку ниже.",
            view=launch,
            allowed_mentions=discord.AllowedMentions.none(),
        )
    except discord.HTTPException:
        log.exception("Не удалось отправить магазин")
        return
    launch.message = message


@bot.hybrid_command(name="магазин", description="Магазин: ловуны, бусты, права и прочее")
@app_commands.describe(category="Пусто — ловуны, «бусты» — бусты, «права» — права, «прочее» — билеты и Бабл ти")
async def magazin_cmd(ctx: commands.Context, *, category: str = "") -> None:
    await say_shop(ctx, category)


@bot.hybrid_command(name="шоп", description="Магазин: ловуны, бусты, права и прочее")
@app_commands.describe(category="Пусто — ловуны, «бусты» — бусты, «права» — права, «прочее» — билеты и Бабл ти")
async def shop_cmd(ctx: commands.Context, *, category: str = "") -> None:
    await say_shop(ctx, category)


@bot.hybrid_command(name="магаз", description="Магазин: ловуны, бусты, права и прочее")
@app_commands.describe(category="Пусто — ловуны, «бусты» — бусты, «права» — права, «прочее» — билеты и Бабл ти")
async def magaz_cmd(ctx: commands.Context, *, category: str = "") -> None:
    await say_shop(ctx, category)


# ===================== ЛОВУНЫ И БУСТЫ =====================

def build_lovun_income_embed(guild_id: int, user_id: int) -> discord.Embed:
    entry = catcher_accrue(guild_id, user_id)
    rate = catcher_rate(entry)
    pending = float(entry.get("catcher_pending") or 0.0)
    total = int(entry.get("catcher_total") or 0) + int(pending)
    owned = [LOVUN_BY_ID[cid] for cid in (entry.get("catchers") or []) if cid in LOVUN_BY_ID]
    embed = image_embed("lovun", color=discord.Color.gold())
    embed.title = "🐾 Ловуны — доход"
    lines = [
        f"⏱ Суммарный доход: **{format_monkeys(rate)} в час**",
        f"💰 Накоплено и ждёт сбора: **{format_monkeys(int(pending))}**",
        f"🏆 Принесли за всё время: **{format_monkeys(total)}**",
        "",
    ]
    if owned:
        lines.append("**Кто куплен:**")
        for item in owned:
            stars = lovun_star_level(entry, item["id"])
            lines.append(
                f"{item['emoji']} {item['name']} — {lovun_stars(stars)} ({stars}/{MAX_LOVUN_STARS}) — "
                f"+{format_monkeys(lovun_income(item, stars))} в час"
            )
    else:
        lines.append("Ловунов пока нет — купи первого в `!магазин` → «🐾 Ловуны».")
    lines.append("")
    lines.append("Улучшить ловунов до ⭐⭐: `!магазин` → «🐾 Ловуны».")
    lines.append("Забрать накопленное: `!ловун собрать`")
    embed.description = "\n".join(lines)
    return embed


async def collect_catchers(ctx: commands.Context) -> None:
    guild_id, user_id = ctx.guild.id, ctx.author.id
    entry = catcher_accrue(guild_id, user_id)
    rate = catcher_rate(entry)
    if rate <= 0:
        await ctx.reply(
            "🐾 У тебя пока нет ловунов — купи их в `!магазин` → «🐾 Ловуны».",
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    pending = float(entry.get("catcher_pending") or 0.0)
    amount = int(pending)
    if amount <= 0:
        embed = image_embed("lovun", color=discord.Color.gold())
        embed.title = "🧺 Пока пусто"
        embed.description = (
            f"Ловуны ещё не накопили обезьянок — они приносят **{format_monkeys(rate)} в час**.\n"
            "Загляни позже и снова напиши `!ловун собрать`."
        )
        await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())
        return
    entry["catcher_pending"] = pending - amount
    entry["catcher_total"] = int(entry.get("catcher_total") or 0) + amount
    mark_progress_dirty()
    new_balance = balance_add(guild_id, user_id, amount)
    embed = image_embed("lovun", color=discord.Color.gold())
    embed.title = "🧺 Ловуны принесли добычу!"
    embed.description = (
        f"Ты собрал **+{format_monkeys(amount)}** с ловунов! 🐾\n"
        f"⏱ Они приносят **{format_monkeys(rate)} в час**\n"
        f"🏆 Всего принесли за всё время: **{format_monkeys(int(entry['catcher_total']))}**\n"
        f"🐵 Баланс: **{format_monkeys(new_balance)}**"
    )
    await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())


async def say_lovun(ctx: commands.Context, action_raw: str = "") -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    action = str(action_raw or "").strip().casefold()
    if action in ("собрать", "забрать", "collect"):
        await collect_catchers(ctx)
    elif action in ("", "доход", "income", "статистика", "статы"):
        await ctx.reply(
            embed=build_lovun_income_embed(ctx.guild.id, ctx.author.id),
            allowed_mentions=discord.AllowedMentions.none(),
        )
    else:
        await ctx.reply(
            "🐾 Напиши `!ловун доход` — сколько приносят ловуны, или `!ловун собрать` — забрать накопленных обезьянок.",
            allowed_mentions=discord.AllowedMentions.none(),
        )


@bot.hybrid_command(name="ловун", description="Ловуны: доход и сбор обезьянок")
@app_commands.describe(action="«доход» — статистика, «собрать» — забрать накопленное")
async def lovun_cmd(ctx: commands.Context, *, action: str = "") -> None:
    await say_lovun(ctx, action)


def build_boosts_embed(guild_id: int, user_id: int) -> discord.Embed:
    entry = progress_get(guild_id, user_id)
    boosts = entry.get("boosts") or {}
    embed = image_embed("boost", color=discord.Color.gold())
    embed.title = "⭐ Твои активные бусты"
    lines: list[str] = []
    for item in BOOST_ITEMS:
        level = int(boosts.get(item["id"], 0) or 0)
        if level <= 0:
            continue
        bonus = boost_bonus_value(item, level)
        lines.append(f"{item['emoji']} **{item['name']}** — {shop_stars(level)} ({level}/{MAX_BOOST_STARS})")
        lines.append(f"• Эффект: {item['desc']} Твой бонус: **{_pct(bonus)}**")
        lines.append(
            f"• База +{int(round(float(item['bonus']) * 100))}%, "
            f"каждая звезда даёт +{int(round(float(item['step']) * 100))}%"
        )
        if level < MAX_BOOST_STARS:
            lines.append(f"• Следующая прокачка: **{format_monkeys(boost_upgrade_price(item, level))}**")
        else:
            lines.append("• Прокачан до максимума ⭐⭐⭐⭐⭐")
        lines.append("")
    if not lines:
        embed.description = (
            "Активных бустов пока нет. Купи первый в `!магазин` → «⭐ Бусты» — "
            "они сразу начнут работать! 🛒"
        )
    else:
        embed.description = "\n".join(lines).rstrip()
        embed.set_footer(text="Прокачивать бусты — в !магазин → «⭐ Бусты»")
    return embed


async def say_boosts(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    await ctx.reply(
        embed=build_boosts_embed(ctx.guild.id, ctx.author.id),
        allowed_mentions=discord.AllowedMentions.none(),
    )


@bot.hybrid_command(name="бусты", description="Твои активные бусты и их статы")
async def busty_cmd(ctx: commands.Context) -> None:
    await say_boosts(ctx)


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
ROBBERY_FAIL_CHANCE = 0.55
ROBBERY_FINE_CHANCE = 0.20
ROBBERY_SUCCESS_MIN = 2500
ROBBERY_SUCCESS_MAX = 10000
ROBBERY_FINE_MIN = 500
ROBBERY_FINE_MAX = 15000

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
    robber_bonus = boost_bonus_for(guild_id, user_id, "thief")
    base_success = chance_get(guild_id, "robbery_success") / 100.0
    base_fine = chance_get(guild_id, "robbery_fine") / 100.0
    if base_success + base_fine > 1.0:
        base_fine = max(0.0, 1.0 - base_success)
    base_fail = max(0.0, 1.0 - base_success - base_fine)
    success_chance = min(0.95, base_success + robber_bonus)
    fail_chance = max(0.0, base_fail - robber_bonus)
    if roll < success_chance:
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
    elif roll < success_chance + fail_chance:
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


@bot.hybrid_command(name="ограбление", description="Ограбить банк: 2500–10000 обезьянок или штраф до 15 000")
async def ograblenie_cmd(ctx: commands.Context) -> None:
    await say_robbery(ctx)


@bot.hybrid_command(name="граба", description="Ограбить банк: 2500–10000 обезьянок или штраф до 15 000")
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
DUEL_BASE_HIT_CHANCE = 0.5
DUEL_COLOR = discord.Color.from_rgb(255, 196, 0)
DUEL_MISS_COLOR = discord.Color.from_rgb(255, 140, 0)
DUEL_GRAY = discord.Color.from_rgb(110, 113, 125)
DUEL_BUSY: set[tuple[int, int]] = set()


def duel_hit_chance(guild_id: int, user_id: int) -> float:
    """Шанс попадания на выстреле: 50% + бонус «Меткий стрелок»."""
    return min(1.0, chance_get(guild_id, "duel_hit") / 100.0 + boost_bonus_for(guild_id, user_id, "sniper"))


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
            f"🔒 Кнопки «Принять» и «Отказаться» активны только для **{target_name}**."
        ),
        color=DUEL_COLOR,
    )
    attach_image(embed, "duel")
    return embed


def duel_turn_text(duel: DuelState) -> str:
    shooter = duel.shooter()
    chance = int(round(duel_hit_chance(duel.guild.id, shooter.id) * 100))
    return (
        f"🎯 Очередь стрелять: **{_duel_name(shooter)}** — кнопка активна только для него!\n"
        f"🔫 Шанс попадания: **{chance}%**"
    )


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
            f"🎯 Сейчас стреляет **{_duel_name(shooter)}** — цель: **{_duel_name(other)}**.\n"
            f"💥 Жми «Выстрел» на своей очереди — кнопка активна только для **{_duel_name(shooter)}**.\n"
            f"🔫 Шанс попадания: **{int(round(duel_hit_chance(duel.guild.id, shooter.id) * 100))}%**"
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
            f"🎯 Теперь стреляет **{_duel_name(other)}** — кнопка активна только для него!\n"
            f"🔫 Шанс попадания: **{int(round(duel_hit_chance(duel.guild.id, other.id) * 100))}%**"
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
        # Кто стреляет первым — решает жребий 50/50; дальше каждый бьёт со своим шансом
        duel.order = [duel.target, duel.challenger] if random.random() < 0.5 else [duel.challenger, duel.target]
        duel.turn_index = 0
        duel.winner_id = None
        shooter = duel.shooter()
        await interaction.response.edit_message(
            content=f"{shooter.mention}, твой ход! 🔫",
            embed=build_duel_shot_embed(duel),
            view=DuelShotView(duel),
            allowed_mentions=discord.AllowedMentions(users=True),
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
        shooter = duel.shooter()
        shooter_name = getattr(shooter, "display_name", None) or getattr(shooter, "name", None) or "игрок"
        self.shoot_button = discord.ui.Button(
            label=f"🔫 Выстрел · ходит {str(shooter_name)[:22]}",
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
                    f"⛔ Сейчас не твой ход! Кнопка «Выстрел» активна только для **{_duel_name(shooter)}**.",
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
        chance = duel_hit_chance(duel.guild.id, shooter.id)
        if random.random() < chance:
            duel.stage = "finished"
            duel.winner_id = shooter.id
            _duel_release(duel)
            winner_balance = None
            loser_balance = None
            if duel.bet > 0:
                loser_balance = balance_add(duel.guild.id, other.id, -duel.bet, allow_negative=True)
                winner_balance = balance_add(duel.guild.id, shooter.id, duel.bet)
            embed = build_duel_win_embed(duel, shooter, other, winner_balance, loser_balance)
            await interaction.response.edit_message(content="", embed=embed, view=None)
        else:
            duel.turn_index = 1 - duel.turn_index
            next_shooter = duel.shooter()
            embed = build_duel_miss_embed(duel, shooter)
            await interaction.response.edit_message(
                content=f"{next_shooter.mention}, твой ход! 🔫",
                embed=embed,
                view=DuelShotView(duel),
                allowed_mentions=discord.AllowedMentions(users=True),
            )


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


# ===================== МОГГ =====================

MOGG_SUCCESS_PHRASES: tuple[str, ...] = (
    "💪 {mogger} моггнул {target}! Тот даже не понял, что произошло.",
    "🔥 {target} моггнут. Сопротивление было бесполезным.",
    "😎 {mogger} моггнул {target} — теперь тот смотрит на него снизу вверх.",
    "🏆 Могг прошёл успешно: {target} раздавлен аурой {mogger}.",
    "⚡ {target} официально моггнут. Челюсть {mogger} вне конкуренции.",
    "💅 {mogger} моггнул {target} так, что у того пропал сон.",
    "👑 Могг засчитан: {target} признал превосходство {mogger}.",
    "🚀 {mogger} моггнул {target} — аура +1000, самооценка {target} −1000.",
    "🎯 Могг в цель! {target} пытается вспомнить, где его место.",
    "🥇 {target} моггнут чисто и безупречно. Даже зеркало {mogger} завидует.",
)

MOGG_FAIL_PHRASES: tuple[str, ...] = (
    "❌ Не вышло: {target} даже не заметил попытки {mogger} моггнуть.",
    "😬 {mogger} попытался моггнуть {target}, но получилось как-то жалко.",
    "💀 Могг провалился: {target} посмотрел на {mogger} и засмеялся.",
    "🤡 {mogger} моггнул {target}... в своих фантазиях. В реальности — мимо.",
    "🚫 {target} заблокировал могг {mogger} одним лишь взглядом.",
    "📉 Аура не выдержала: {target} остался в форме, а {mogger} — нет.",
    "😅 Не сегодня: {target} устоял перед моггом {mogger}.",
    "🫠 Могг {mogger} растаял на полпути. {target} даже не моргнул.",
    "🧱 Могг {mogger} отскочил от {target}, как мяч от стены.",
    "🥴 {mogger} попытался моггнуть {target}, но споткнулся на ровном месте.",
)


async def say_mogg(ctx: commands.Context, target_raw: str = "") -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    query = normalize_member_query(target_raw)
    if not query:
        await ctx.reply(
            "💪 Напиши, кого моггнуть: `!могг @ник` или `!могг Ник`",
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    target = resolve_member_by_query(ctx.guild, target_raw)
    if target is None:
        await ctx.reply(
            f"💪 Не нашёл участника «{query[:100]}» на сервере.",
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    if target.id == ctx.author.id:
        await ctx.reply(
            "💪 Себя моггнуть нельзя — ты и так уже легенда. Выбери кого-нибудь другого!",
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    if getattr(target, "bot", False):
        await ctx.reply(
            "💪 Бота моггнуть нельзя — у него иммунитет. Попробуй кого-нибудь из смертных!",
            allowed_mentions=discord.AllowedMentions.none(),
        )
        return
    mogger_name = discord.utils.escape_markdown(getattr(ctx.author, "display_name", None) or ctx.author.name)
    target_name = discord.utils.escape_markdown(getattr(target, "display_name", None) or target.name)
    success = random.random() < chance_get(ctx.guild.id, "mogg_success") / 100.0
    pool = MOGG_SUCCESS_PHRASES if success else MOGG_FAIL_PHRASES
    phrase = random.choice(pool).format(mogger=f"**{mogger_name}**", target=f"**{target_name}**")
    embed = discord.Embed(
        title="💪 Могг удался!" if success else "❌ Могг не удался",
        description=phrase,
        color=discord.Color.green() if success else discord.Color.red(),
    )
    await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="могг", description="Попытаться моггнуть участника (шанс 50/50)")
@app_commands.guilds(MAIN_GUILD)
@app_commands.describe(target="Ник или @упоминание участника")
async def mogg_cmd(ctx: commands.Context, *, target: str = "") -> None:
    await say_mogg(ctx, target)


@bot.hybrid_command(name="мог", description="Попытаться моггнуть участника (шанс 50/50)")
@app_commands.guilds(MAIN_GUILD)
@app_commands.describe(target="Ник или @упоминание участника")
async def mog_cmd(ctx: commands.Context, *, target: str = "") -> None:
    await say_mogg(ctx, target)


@bot.hybrid_command(name="моггнуть", description="Попытаться моггнуть участника (шанс 50/50)")
@app_commands.guilds(MAIN_GUILD)
@app_commands.describe(target="Ник или @упоминание участника")
async def moggnut_cmd(ctx: commands.Context, *, target: str = "") -> None:
    await say_mogg(ctx, target)


@bot.hybrid_command(name="могнуть", description="Попытаться моггнуть участника (шанс 50/50)")
@app_commands.guilds(MAIN_GUILD)
@app_commands.describe(target="Ник или @упоминание участника")
async def mognut_cmd(ctx: commands.Context, *, target: str = "") -> None:
    await say_mogg(ctx, target)


@bot.hybrid_command(name="mogg", description="Попытаться моггнуть участника (шанс 50/50)")
@app_commands.guilds(MAIN_GUILD)
@app_commands.describe(target="Ник или @упоминание участника")
async def mogg_en_cmd(ctx: commands.Context, *, target: str = "") -> None:
    await say_mogg(ctx, target)


@bot.hybrid_command(name="mog", description="Попытаться моггнуть участника (шанс 50/50)")
@app_commands.guilds(MAIN_GUILD)
@app_commands.describe(target="Ник или @упоминание участника")
async def mog_en_cmd(ctx: commands.Context, *, target: str = "") -> None:
    await say_mogg(ctx, target)


# ===================== БИЗНЕС: UI И КОМАНДЫ =====================

def _business_image(entry: dict[str, Any], level: int | None = None) -> str:
    lvl = max(1, min(BUSINESS_MAX_STARS, int(level or entry.get("level") or 1)))
    biz_id = str(entry.get("type") or "pizza")
    if biz_id not in BUSINESS_BY_ID:
        biz_id = "pizza"
    return f"biz_{biz_id}_{lvl}"


async def _reply_business(ctx: commands.Context, **kwargs: Any) -> Any:
    kwargs.setdefault("allowed_mentions", discord.AllowedMentions.none())
    if getattr(ctx, "interaction", None) is not None:
        try:
            return await ctx.reply(ephemeral=True, **kwargs)
        except discord.HTTPException:
            log.exception("Не удалось отправить ответ по бизнесу")
            return None
    try:
        return await ctx.reply(**kwargs)
    except discord.HTTPException:
        log.exception("Не удалось отправить ответ по бизнесу")
        return None


def business_info_embed(guild: Any, member: Any, entry: dict[str, Any], owner_label: str | None = None) -> discord.Embed:
    item = BUSINESS_BY_ID.get(str(entry.get("type") or "")) or BUSINESS_ITEMS[0]
    level = max(1, min(BUSINESS_MAX_STARS, _to_int(entry.get("level")) or 1))
    pending = int(business_pending(entry))
    lifetime = int(entry.get("total") or 0) + pending
    if owner_label is None:
        owner_label = discord.utils.escape_markdown(
            getattr(member, "display_name", None) or getattr(member, "name", None) or "?"
        )
    embed = discord.Embed(
        title=f"🏢 Бизнес — {item['emoji']} {business_display_name(entry)}",
        color=discord.Color.gold(),
    )
    embed.description = (
        f"👤 Владелец: **{owner_label}**\n"
        f"🏷 Вывеска: **{discord.utils.escape_markdown(str(entry.get('name') or item['name']))}**\n"
        f"⭐ Уровень: **{level}/{BUSINESS_MAX_STARS}** {shop_stars(level)} — {business_career(item, level)}\n"
        f"⏱ Доход: **{format_monkeys(business_income(level))} в час**\n"
        f"💰 Сейчас в кассе: **{format_monkeys(pending)}**\n"
        f"🏆 Накопления за всё время: **{format_monkeys(lifetime)}**"
    )
    embed.set_thumbnail(url=_image_url(_business_image(entry)))
    embed.set_footer(text="Собрать доход: !биз собрать · Улучшить: !биз купить")
    return embed


def business_catalog_embed(item: dict[str, Any]) -> discord.Embed:
    lines = [str(item.get("desc") or ""), ""]
    for index in range(BUSINESS_MAX_STARS):
        lines.append(
            f"{shop_stars(index + 1)} ({index + 1}) — **{item['careers'][index]}** · "
            f"{format_monkeys(BUSINESS_LEVEL_INCOME[index])} в час"
        )
    lines += [
        "",
        f"💰 Цена: **{format_monkeys(BUSINESS_PRICE)}**",
        "Купить: `!биз купить` · Доход после покупки: 100 обезьянок в час.",
    ]
    embed = discord.Embed(
        title=f"{item['emoji']} {item['name']} — бизнес",
        description="\n".join(lines),
        color=discord.Color.gold(),
    )
    embed.set_thumbnail(url=_image_url(f"biz_{item['id']}_5"))
    return embed


async def say_business_overview(ctx: commands.Context) -> None:
    embed = discord.Embed(
        title="🏢 Бизнес-центр",
        description=(
            "Покупай и развивай своё дело — **один бизнес** на игрока!\n\n"
            "**Команды:**\n"
            "• `!биз инфо` — твоя статистика\n"
            "• `!биз инфо @ник` или `!биз инфо Ник` — бизнес участника\n"
            "• `!биз инфо (название)` — найти бизнес по вывеске или посмотреть каталог\n"
            "• `!биз купить` — купить бизнес или улучшить свой\n"
            "• `!биз собрать` — забрать накопленный доход\n\n"
            f"💰 Цена любого бизнеса: **{format_monkeys(BUSINESS_PRICE)}**\n"
            f"⭐ Прокачка до {shop_stars(BUSINESS_MAX_STARS)} (5 звёзд)\n"
            "📈 Доход в час: 1★ — 100 · 2★ — 500 · 3★ — 1 000 · 4★ — 5 000 · 5★ — 10 000\n"
            "🛠 Улучшение: 2★ — 250 000 · 3★ — 500 000 · 4★ — 750 000 · 5★ — 1 000 000 обезьянок"
        ),
        color=discord.Color.gold(),
    )
    embed.set_thumbnail(url=_image_url("biz_pizza_5"))
    await _reply_business(ctx, embed=embed)


async def say_business_info(ctx: commands.Context, target_raw: str = "") -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    gid = ctx.guild.id
    query = " ".join(str(target_raw or "").split())
    if not query:
        entry = business_get(gid, ctx.author.id)
        if entry is None:
            await _reply_business(
                ctx,
                content=(
                    "🏢 У тебя ещё нет бизнеса. Купи его: `!биз купить` — "
                    f"любой бизнес стоит **{format_monkeys(BUSINESS_PRICE)}**."
                ),
            )
            return
        await _reply_business(ctx, embed=business_info_embed(ctx.guild, ctx.author, entry))
        return
    member = resolve_member_by_query(ctx.guild, query)
    if member is not None:
        entry = business_get(gid, member.id)
        if entry is None:
            name = discord.utils.escape_markdown(getattr(member, "display_name", None) or member.name)
            await _reply_business(ctx, content=f"🏢 У участника **{name}** пока нет бизнеса.")
            return
        await _reply_business(ctx, embed=business_info_embed(ctx.guild, member, entry))
        return
    needle = query.casefold().lstrip("@").strip()
    found: list[tuple[str, dict[str, Any]]] = []
    for uid_raw, entry in (BUSINESSES.get(str(gid)) or {}).items():
        if not isinstance(entry, dict):
            continue
        item = BUSINESS_BY_ID.get(entry.get("type")) or {}
        hay = " ".join(
            [str(entry.get("name") or ""), str(item.get("name") or ""), " ".join(item.get("careers") or ())]
        ).casefold()
        if needle and needle in hay:
            found.append((uid_raw, entry))
    if found:
        found.sort(key=lambda pair: (0 if needle in str(pair[1].get("name") or "").casefold() else 1, pair[0]))
        uid_raw, entry = found[0]
        owner = ctx.guild.get_member(_to_int(uid_raw) or 0)
        label = None if owner is not None else f"ID {uid_raw}"
        await _reply_business(ctx, embed=business_info_embed(ctx.guild, owner, entry, owner_label=label))
        return
    for item in BUSINESS_ITEMS:
        if needle and (needle in item["name"].casefold() or query == item["emoji"]):
            await _reply_business(ctx, embed=business_catalog_embed(item))
            return
    await _reply_business(
        ctx,
        content=(
            f"🏢 Не нашёл бизнес или участника «{query[:100]}». "
            "Попробуй `!биз инфо @ник` или `!биз инфо название`."
        ),
    )


def business_shop_header_text(guild_id: int, user_id: int, note: str = "") -> str:
    text = (
        "## 🏢 Бизнес-центр\n"
        f"🐵 Твой баланс: **{format_monkeys(balance_get(guild_id, user_id))}**\n"
        f"Купить можно только **один** бизнес · цена любого — **{format_monkeys(BUSINESS_PRICE)}**"
    )
    if note:
        text += f"\n\n{note}"
    return text


class BusinessBuyModal(discord.ui.Modal):
    def __init__(self, shop_view: "BusinessView", biz_id: str) -> None:
        item = BUSINESS_BY_ID.get(biz_id) or BUSINESS_ITEMS[0]
        super().__init__(title=f"Вывеска · {item['name']}"[:45])
        self.shop_view = shop_view
        self.biz_id = biz_id
        self.name_input = discord.ui.TextInput(
            label="Название (вывеска) бизнеса",
            placeholder="Например: «У Пети» или «Мега Пицца»",
            min_length=1,
            max_length=BUSINESS_NAME_MAX,
            required=True,
        )
        self.add_item(self.name_input)

    async def on_submit(self, interaction: discord.Interaction) -> None:
        if interaction.user.id != self.shop_view.user.id:
            try:
                await interaction.response.send_message(
                    "🏢 Это чужой бизнес-центр! Открой свой: `!биз купить`.", ephemeral=True
                )
            except discord.HTTPException:
                pass
            return
        ok, note = buy_business(
            self.shop_view.guild.id, self.shop_view.user.id, self.biz_id, str(self.name_input.value)
        )
        if not ok:
            try:
                await interaction.response.send_message(
                    note, ephemeral=True, allowed_mentions=discord.AllowedMentions.none()
                )
            except discord.HTTPException:
                pass
            return
        new_view = BusinessView(self.shop_view.guild, self.shop_view.user, note=note)
        new_view.message = getattr(interaction, "message", None) or self.shop_view.message
        try:
            await interaction.response.edit_message(view=new_view)
        except discord.HTTPException:
            log.exception("Не удалось обновить бизнес-центр после покупки")
            try:
                await interaction.followup.send(
                    note, ephemeral=True, allowed_mentions=discord.AllowedMentions.none()
                )
            except discord.HTTPException:
                pass


class BusinessView(discord.ui.LayoutView):
    """Бизнес-центр на Components V2: покупка с вывеской и улучшение в одном сообщении."""

    def __init__(self, guild: Any, user: Any, note: str = "") -> None:
        super().__init__(timeout=900)
        self.guild = guild
        self.user = user
        self.note = note
        self.message: Any = None
        self.uid = f"{int(time.time() * 1000) % 10_000_000}{random.randint(1000, 9999)}"
        self._build()

    def _build(self) -> None:
        container = discord.ui.Container(accent_colour=discord.Color.gold())
        container.add_item(discord.ui.TextDisplay(business_shop_header_text(self.guild.id, self.user.id, self.note)))
        entry = business_get(self.guild.id, self.user.id)
        if entry is not None:
            item = BUSINESS_BY_ID.get(str(entry.get("type") or "")) or BUSINESS_ITEMS[0]
            level = max(1, min(BUSINESS_MAX_STARS, _to_int(entry.get("level")) or 1))
            pending = int(business_pending(entry))
            lifetime = int(entry.get("total") or 0) + pending
            text = (
                f"### {item['emoji']} {business_display_name(entry)} — ✅ твой бизнес\n"
                f"⭐ Уровень: {shop_stars(level)} ({level}/{BUSINESS_MAX_STARS}) — {business_career(item, level)}\n"
                f"⏱ Доход: **{format_monkeys(business_income(level))} в час**\n"
                f"💰 В кассе: **{format_monkeys(pending)}** · 🏆 За всё время: **{format_monkeys(lifetime)}**"
            )
            container.add_item(discord.ui.Section(
                discord.ui.TextDisplay(text),
                accessory=discord.ui.Thumbnail(_image_url(_business_image(entry)), description=item["name"]),
            ))
            upgrade_price = business_upgrade_price(level)
            if upgrade_price is None:
                up_btn = discord.ui.Button(
                    label="⭐ Максимум (5/5)",
                    style=discord.ButtonStyle.secondary,
                    disabled=True,
                    custom_id=f"biz:{self.uid}:max",
                )
            else:
                up_btn = discord.ui.Button(
                    label=f"⬆️ Улучшить · {format_price(upgrade_price)}",
                    style=discord.ButtonStyle.primary,
                    custom_id=f"biz:{self.uid}:up",
                )
                up_btn.callback = self._make_upgrade()
            next_income = business_income(min(BUSINESS_MAX_STARS, level + 1))
            helper = (
                "Собрать доход: `!биз собрать` · "
                + (f"На следующем уровне: **{format_monkeys(next_income)} в час**" if level < BUSINESS_MAX_STARS else "🏆 Бизнес на максимуме!")
            )
            container.add_item(discord.ui.Section(discord.ui.TextDisplay(helper), accessory=up_btn))
            container.add_item(discord.ui.Separator())
            container.add_item(discord.ui.TextDisplay("### 🏬 Другие бизнесы\nКупить можно только **один** бизнес — остальные закрыты."))
        else:
            container.add_item(discord.ui.TextDisplay(
                "### 🏬 Выбери свой бизнес\n"
                f"Цена любого — **{format_monkeys(BUSINESS_PRICE)}**. После нажатия «Купить» бот спросит название (вывеску)."
            ))
        for item in BUSINESS_ITEMS:
            is_own = entry is not None and entry.get("type") == item["id"]
            text = (
                f"**{item['emoji']} {item['name']}** — {item['desc']}\n"
                f"1★ {item['careers'][0]} → 5★ {item['careers'][4]}\n"
                f"-# {' → '.join(item['careers'])}"
            )
            container.add_item(discord.ui.Section(
                discord.ui.TextDisplay(text),
                accessory=discord.ui.Thumbnail(_image_url(f"biz_{item['id']}_5"), description=item["name"]),
            ))
            if entry is None:
                btn = discord.ui.Button(
                    label=f"🛒 Купить · {format_price(BUSINESS_PRICE)}",
                    style=discord.ButtonStyle.success,
                    custom_id=f"biz:{self.uid}:buy:{item['id']}",
                )
                btn.callback = self._make_buy(item["id"])
            elif is_own:
                btn = discord.ui.Button(
                    label="✅ Твой бизнес",
                    style=discord.ButtonStyle.secondary,
                    disabled=True,
                    custom_id=f"biz:{self.uid}:own:{item['id']}",
                )
            else:
                btn = discord.ui.Button(
                    label="Уже есть бизнес",
                    style=discord.ButtonStyle.secondary,
                    disabled=True,
                    custom_id=f"biz:{self.uid}:locked:{item['id']}",
                )
            status = "✅ уже твой" if is_own else "📦 не куплен"
            container.add_item(discord.ui.Section(
                discord.ui.TextDisplay(f"💰 Цена: **{format_monkeys(BUSINESS_PRICE)}** · {status}"),
                accessory=btn,
            ))
            container.add_item(discord.ui.Separator())
        container.add_item(discord.ui.TextDisplay(
            "-# Открыть заново: `!биз купить` · Собрать доход: `!биз собрать` · Инфо: `!биз инфо`"
        ))
        self.add_item(container)

    async def _guard(self, interaction: discord.Interaction) -> bool:
        if interaction.user.id != self.user.id:
            try:
                await interaction.response.send_message(
                    "🏢 Это чужой бизнес-центр! Открой свой: `!биз купить`.", ephemeral=True
                )
            except discord.HTTPException:
                pass
            return False
        return True

    def _make_buy(self, biz_id: str):
        async def callback(interaction: discord.Interaction) -> None:
            if not await self._guard(interaction):
                return
            if business_get(self.guild.id, self.user.id) is not None:
                try:
                    await interaction.response.send_message(
                        "У тебя уже есть бизнес — можно иметь только один. Улучшить его можно здесь же.",
                        ephemeral=True,
                    )
                except discord.HTTPException:
                    pass
                return
            try:
                await interaction.response.send_modal(BusinessBuyModal(self, biz_id))
            except discord.HTTPException:
                log.exception("Не удалось открыть окно вывески бизнеса")
        return callback

    def _make_upgrade(self):
        async def callback(interaction: discord.Interaction) -> None:
            if not await self._guard(interaction):
                return
            ok, note = upgrade_business(self.guild.id, self.user.id)
            if not ok:
                try:
                    await interaction.response.send_message(
                        note, ephemeral=True, allowed_mentions=discord.AllowedMentions.none()
                    )
                except discord.HTTPException:
                    pass
                return
            new_view = BusinessView(self.guild, self.user, note=note)
            new_view.message = getattr(interaction, "message", None) or self.message
            try:
                await interaction.response.edit_message(view=new_view)
            except discord.HTTPException:
                log.exception("Не удалось обновить бизнес-центр после улучшения")
        return callback


class BusinessLaunchView(discord.ui.View):
    """Кнопка открытия бизнес-центра для текстовой команды: сам центр откроется ephemeral-сообщением."""

    def __init__(self, guild: Any, user: Any) -> None:
        super().__init__(timeout=300)
        self.guild = guild
        self.user = user
        button = discord.ui.Button(label="🏢 Открыть бизнес-центр", style=discord.ButtonStyle.success)
        button.callback = self._open
        self.add_item(button)

    async def _open(self, interaction: discord.Interaction) -> None:
        if interaction.user.id != self.user.id:
            try:
                await interaction.response.send_message(
                    "🏢 Это чужой бизнес-центр! Открой свой: `!биз купить`.", ephemeral=True
                )
            except discord.HTTPException:
                pass
            return
        view = BusinessView(self.guild, interaction.user)
        try:
            await interaction.response.send_message(
                view=view, ephemeral=True, allowed_mentions=discord.AllowedMentions.none()
            )
        except discord.HTTPException:
            log.exception("Не удалось открыть бизнес-центр")
            return
        prompt_message = getattr(interaction, "message", None)
        if prompt_message is not None:
            try:
                await prompt_message.delete()
            except (discord.Forbidden, discord.HTTPException):
                pass


async def say_business_shop(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    if getattr(ctx, "interaction", None) is not None:
        view = BusinessView(ctx.guild, ctx.author)
        try:
            message = await ctx.reply(view=view, ephemeral=True, allowed_mentions=discord.AllowedMentions.none())
        except discord.HTTPException:
            log.exception("Не удалось отправить бизнес-центр")
            return
        view.message = message
        return
    launch = BusinessLaunchView(ctx.guild, ctx.author)
    try:
        message = await ctx.reply(
            "🏢 Бизнес-центр откроется **только для тебя** — нажми кнопку ниже.",
            view=launch,
            allowed_mentions=discord.AllowedMentions.none(),
        )
    except discord.HTTPException:
        log.exception("Не удалось отправить бизнес-центр")
        return
    launch.message = message


async def say_business_collect(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    entry, amount, info = collect_business(ctx.guild.id, ctx.author.id)
    if entry is None:
        await _reply_business(ctx, content=str(info))
        return
    item = BUSINESS_BY_ID.get(str(entry.get("type") or "")) or BUSINESS_ITEMS[0]
    level = max(1, min(BUSINESS_MAX_STARS, _to_int(entry.get("level")) or 1))
    if amount <= 0:
        pending = int(business_pending(entry))
        await _reply_business(
            ctx,
            content=(
                f"💰 В кассе бизнеса **{business_display_name(entry)}** пока пусто "
                f"({format_monkeys(pending)}). Доход: **{format_monkeys(business_income(level))} в час** — "
                "загляни позже или улучши бизнес: `!биз купить`."
            ),
        )
        return
    embed = discord.Embed(
        title="💰 Доход собран!",
        description=(
            f"🏢 {item['emoji']} **{business_display_name(entry)}** принёс **{format_monkeys(amount)}**!\n"
            f"🐵 Твой баланс: **{format_monkeys(int(info))}**\n"
            f"🏆 Всего заработано бизнесом: **{format_monkeys(int(entry.get('total') or 0))}**\n"
            f"⏱ Доход: **{format_monkeys(business_income(level))} в час**"
        ),
        color=discord.Color.green(),
    )
    embed.set_thumbnail(url=_image_url(_business_image(entry)))
    await _reply_business(ctx, embed=embed)


@bot.hybrid_group(name="бизнес", aliases=["биз"], description="Бизнес: инфо, покупка, сбор дохода", invoke_without_command=True, case_insensitive=True)
@app_commands.guilds(MAIN_GUILD)
async def business_cmd(ctx: commands.Context) -> None:
    await say_business_overview(ctx)


@business_cmd.command(name="инфо", aliases=["информация"], description="Статистика бизнеса: свой, @ник/ник или название")
@app_commands.describe(target="Ник, @упоминание или название бизнеса (необязательно)")
async def business_info_cmd(ctx: commands.Context, *, target: str = "") -> None:
    await say_business_info(ctx, target)


@business_cmd.command(name="купить", aliases=["покупка", "приобрести"], description="Купить бизнес за 100 000 обезьянок или улучшить свой")
async def business_buy_cmd(ctx: commands.Context) -> None:
    await say_business_shop(ctx)


@business_cmd.command(name="собрать", description="Собрать накопленный доход бизнеса")
async def business_collect_cmd(ctx: commands.Context) -> None:
    await say_business_collect(ctx)


@business_cmd.command(name="топ", aliases=["топы"], description="Топ бизнесов по количеству обезьянок в кассе")
async def business_top_cmd(ctx: commands.Context) -> None:
    await say_business_top(ctx)


# ===================== ТОП БИЗНЕСОВ И БРАВЛ СТАРС =====================

def business_top_rows(guild_id: int, limit: int = 10) -> list[tuple[int, dict[str, Any], float]]:
    now = time.time()
    rows: list[tuple[int, dict[str, Any], float]] = []
    for uid_raw, entry in (BUSINESSES.get(str(guild_id)) or {}).items():
        if not isinstance(entry, dict):
            continue
        uid = _to_int(uid_raw)
        if uid is None:
            continue
        rows.append((uid, entry, business_pending(entry, now)))
    rows.sort(key=lambda item: (-item[2], item[0]))
    return rows[:limit]


async def say_business_top(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    rows = business_top_rows(ctx.guild.id, 10)
    embed = discord.Embed(title="🏆 Топ бизнесов", color=discord.Color.gold())
    embed.set_thumbnail(url=_image_url("biz_pizza_5"))
    if not rows:
        embed.description = "Пока никто не купил бизнес — стань первым: `!биз купить`!"
    else:
        medals = {1: "🥇", 2: "🥈", 3: "🥉"}
        lines = []
        for index, (uid, entry, pending) in enumerate(rows, 1):
            member = ctx.guild.get_member(uid)
            if member is not None:
                owner = discord.utils.escape_markdown(getattr(member, "display_name", None) or member.name)
            else:
                owner = f"ID {uid}"
            item = BUSINESS_BY_ID.get(str(entry.get("type") or "")) or BUSINESS_ITEMS[0]
            level = max(1, min(BUSINESS_MAX_STARS, _to_int(entry.get("level")) or 1))
            rank = medals.get(index, f"**{index}.**")
            lines.append(
                f"{rank} **{owner}** — {item['emoji']} **{business_display_name(entry)}** "
                f"· вид: {item['name']} · 💰 в кассе: **{format_monkeys(int(pending))}** · {shop_stars(level)}"
            )
        embed.description = "\n".join(lines) + "\n\n-# Топ считается по деньгам, которые сейчас лежат в кассе бизнеса."
    await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="топбизнес", description="Топ бизнесов по деньгам в кассе")
@app_commands.guilds(MAIN_GUILD)
async def topbiznes_cmd(ctx: commands.Context) -> None:
    await say_business_top(ctx)


@bot.hybrid_command(name="топбиз", description="Топ бизнесов по деньгам в кассе")
@app_commands.guilds(MAIN_GUILD)
async def topbiz_cmd(ctx: commands.Context) -> None:
    await say_business_top(ctx)


@bot.hybrid_command(name="топбизнесы", description="Топ бизнесов по деньгам в кассе")
@app_commands.guilds(MAIN_GUILD)
async def topbiznesy_cmd(ctx: commands.Context) -> None:
    await say_business_top(ctx)


@bot.hybrid_command(name="топбизы", description="Топ бизнесов по деньгам в кассе")
@app_commands.guilds(MAIN_GUILD)
async def topbizy_cmd(ctx: commands.Context) -> None:
    await say_business_top(ctx)


BRAWL_MODES: tuple[str, ...] = (
    "Столкновение (соло)",
    "Броулбол",
    "Захват кристаллов",
    "Ограбление",
    "Горячая зона",
    "Награда за поимку",
    "Нокаут",
)

BRAWL_BRAWLERS: tuple[str, ...] = (
    "Шелли", "Кольт", "Булл", "Эль Примо", "Джесси", "Нита", "Динамайк", "Брок", "Рико",
    "Дэррил", "Пенни", "Карл", "Пайпер", "Бо", "Спайк", "Кроу", "Мортис", "Леон", "Сэнди",
    "Эдгар", "Гейл", "Сью", "Фрэнк", "Поко", "Роза", "Барли", "Джеки", "Байрон", "Мэг",
    "Скуик", "Лу", "Белль", "Эмз", "Грифф", "Эш", "Сэм", "Мэнди", "Гас", "Базз", "Чарли",
    "Кит", "Драко", "Кенджи", "Майп", "Джуджу", "Шейд", "Кловер", "Мэйбл", "Олли", "Финкс",
    "Лини", "Хэнк", "Ларри и Лори", "Клит", "Энжело", "Тик", "8-Бит",
)

BRAWL_MIN_MATCHES = 1
BRAWL_MAX_MATCHES = 5
BRAWL_WIN_CHANCE = 0.70
BRAWL_WIN_MIN = 10
BRAWL_WIN_MAX = 18
BRAWL_LOSS_MIN = 4
BRAWL_LOSS_MAX = 8


def format_trophies(amount: int) -> str:
    n = abs(int(amount))
    word = "кубков"
    if n % 100 not in (11, 12, 13, 14):
        last = n % 10
        if last == 1:
            word = "кубок"
        elif 2 <= last <= 4:
            word = "кубка"
    return f"{n:,}".replace(",", " ") + " " + word


def brawl_trophies_get(guild_id: int, user_id: int) -> int:
    return max(0, _to_int(progress_get(guild_id, user_id).get("brawl_trophies")) or 0)


def brawl_roll_match(rng: Any = None) -> dict[str, Any]:
    rng = rng or random
    mode = rng.choice(BRAWL_MODES)
    brawler = rng.choice(BRAWL_BRAWLERS)
    if rng.random() < BRAWL_WIN_CHANCE:
        win = True
        delta = rng.randint(BRAWL_WIN_MIN, BRAWL_WIN_MAX)
    else:
        win = False
        delta = -rng.randint(BRAWL_LOSS_MIN, BRAWL_LOSS_MAX)
    return {"mode": mode, "brawler": brawler, "win": win, "delta": delta}


def brawl_play(
    guild_id: int,
    user_id: int,
    rng: Any = None,
    matches: int | None = None,
) -> tuple[list[dict[str, Any]], int, int]:
    rng = rng or random
    if matches is None:
        count = rng.randint(BRAWL_MIN_MATCHES, BRAWL_MAX_MATCHES)
    else:
        count = max(BRAWL_MIN_MATCHES, min(BRAWL_MAX_MATCHES, int(matches)))
    results = [brawl_roll_match(rng) for _ in range(count)]
    total_delta = sum(int(match["delta"]) for match in results)
    old = brawl_trophies_get(guild_id, user_id)
    new_total = max(0, old + total_delta)
    progress_set(guild_id, user_id, "brawl_trophies", new_total)
    return results, total_delta, new_total


async def say_brawl(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    results, delta, total = brawl_play(ctx.guild.id, ctx.author.id)
    lines = []
    for index, match in enumerate(results, 1):
        if match["win"]:
            outcome = f"🏆 победа, **+{match['delta']}** кубков"
        else:
            outcome = f"💀 поражение, **−{abs(int(match['delta']))}** кубков"
        lines.append(
            f"{index}. Сыграл за **{match['brawler']}** в режиме **{match['mode']}** — {outcome}"
        )
    sign = f"+{delta}" if delta >= 0 else f"−{abs(delta)}"
    embed = discord.Embed(
        title=f"🎮 Бравл Старс — каток сыграно: {len(results)}",
        description=(
            "\n".join(lines)
            + f"\n\n**Итого:** {sign} кубков\n🏆 Всего: **{format_trophies(total)}**"
        ),
        color=discord.Color.green() if delta >= 0 else discord.Color.red(),
    )
    await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())


def brawl_top_rows(guild_id: int, limit: int = 10) -> list[tuple[int, int]]:
    rows: list[tuple[int, int]] = []
    for uid_raw, entry in (PROGRESS.get(str(guild_id)) or {}).items():
        if not isinstance(entry, dict):
            continue
        uid = _to_int(uid_raw)
        if uid is None:
            continue
        trophies = max(0, _to_int(entry.get("brawl_trophies")) or 0)
        if trophies > 0:
            rows.append((uid, trophies))
    rows.sort(key=lambda item: (-item[1], item[0]))
    return rows[:limit]


async def say_brawl_top(ctx: commands.Context) -> None:
    if ctx.guild is None:
        await ctx.reply("Эта команда работает только на сервере.")
        return
    rows = brawl_top_rows(ctx.guild.id, 10)
    embed = discord.Embed(title="🏆 Топ Бравл Старс", color=discord.Color.purple())
    if not rows:
        embed.description = "Пока никто не играл — начни первым: `!бравл` или `/бравлстарс`!"
    else:
        medals = {1: "🥇", 2: "🥈", 3: "🥉"}
        lines = []
        for index, (uid, trophies) in enumerate(rows, 1):
            member = ctx.guild.get_member(uid)
            if member is not None:
                name = discord.utils.escape_markdown(getattr(member, "display_name", None) or member.name)
            else:
                name = f"ID {uid}"
            rank = medals.get(index, f"**{index}.**")
            lines.append(f"{rank} **{name}** — 🏆 **{format_trophies(trophies)}**")
        embed.description = "\n".join(lines) + "\n\n-# Топ по кубкам Бравл Старс. Сыграть: `!бравл`"
    await ctx.reply(embed=embed, allowed_mentions=discord.AllowedMentions.none())


@bot.hybrid_command(name="бравлстарс", description="Сыграть 1–5 каток в Бравл Старс (в среднем +8 кубков за катку)")
@app_commands.guilds(MAIN_GUILD)
async def brawlstars_cmd(ctx: commands.Context) -> None:
    await say_brawl(ctx)


@bot.hybrid_command(name="бравл", description="Сыграть 1–5 каток в Бравл Старс (в среднем +8 кубков за катку)")
@app_commands.guilds(MAIN_GUILD)
async def brawl_cmd(ctx: commands.Context) -> None:
    await say_brawl(ctx)


@bot.hybrid_command(name="бс", description="Сыграть 1–5 каток в Бравл Старс (в среднем +8 кубков за катку)")
@app_commands.guilds(MAIN_GUILD)
async def bs_cmd(ctx: commands.Context) -> None:
    await say_brawl(ctx)


@bot.hybrid_command(name="бстопы", description="Топ игроков Бравл Старс по кубкам")
@app_commands.guilds(MAIN_GUILD)
async def bstopy_cmd(ctx: commands.Context) -> None:
    await say_brawl_top(ctx)


@bot.hybrid_command(name="бстоп", description="Топ игроков Бравл Старс по кубкам")
@app_commands.guilds(MAIN_GUILD)
async def bstop_cmd(ctx: commands.Context) -> None:
    await say_brawl_top(ctx)


@bot.hybrid_command(name="бравлтоп", description="Топ игроков Бравл Старс по кубкам")
@app_commands.guilds(MAIN_GUILD)
async def brawltop_cmd(ctx: commands.Context) -> None:
    await say_brawl_top(ctx)


@bot.hybrid_command(name="бравлтопы", description="Топ игроков Бравл Старс по кубкам")
@app_commands.guilds(MAIN_GUILD)
async def brawltopy_cmd(ctx: commands.Context) -> None:
    await say_brawl_top(ctx)


@bot.hybrid_command(name="бравлстарстопы", description="Топ игроков Бравл Старс по кубкам")
@app_commands.guilds(MAIN_GUILD)
async def brawlstarsstopy_cmd(ctx: commands.Context) -> None:
    await say_brawl_top(ctx)


@bot.hybrid_command(name="бравлстарстоп", description="Топ игроков Бравл Старс по кубкам")
@app_commands.guilds(MAIN_GUILD)
async def brawlstarsstop_cmd(ctx: commands.Context) -> None:
    await say_brawl_top(ctx)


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



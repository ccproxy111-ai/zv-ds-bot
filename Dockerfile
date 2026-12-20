FROM python:3.12-slim

WORKDIR /app

COPY requirements.txt .
RUN pip install --no-cache-dir -r requirements.txt

COPY bot.py .

ENV CONFIG_PATH=/app/data/config.json
CMD ["python", "bot.py"]

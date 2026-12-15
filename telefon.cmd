@echo off
cd /d "%~dp0"
echo Kasuta ainult oma usaldusvaarses koduvorgus. Teised samas vorgus saavad samuti lehe avada.
node server.js --wifi
pause

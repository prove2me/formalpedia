-- Prove2me | solution 1 for Fig8C.demo_chunk_6
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T20:03:29.107994+00:00
-- url     : https://prove2.me/submissions/efaad505-4e4a-4f97-a72d-983415f6635d

import Definitions.hex_b4.hex_56.Def_Fig8Shooting_Demo

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : runD hd 40 X6 DA6 DB6 DC6 = some (X7, DA7, DB7, DC7) := by decide +kernel

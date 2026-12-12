-- Prove2me | solution 1 for Fig8C.cert_chunk_8
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:23:11.392375+00:00
-- url     : https://prove2.me/submissions/240b0130-eb58-4cf1-8e93-d2d8697579be

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : runS hd h2I chkFar 40 X8 N8 = some (X9, N9) := by decide +kernel

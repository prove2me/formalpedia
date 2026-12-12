-- Prove2me | solution 1 for Fig8C.cert_chunk_9
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:23:12.599715+00:00
-- url     : https://prove2.me/submissions/44319372-6829-4f6f-bee9-8f5b0d4098a3

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : runS hd h2I chkFar 40 X9 N9 = some (X10, N10) := by decide +kernel

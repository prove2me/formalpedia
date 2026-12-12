-- Prove2me | solution 1 for Fig8C.demo_chunk_3
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T20:03:25.702188+00:00
-- url     : https://prove2.me/submissions/9d815f70-826e-4499-b37a-12f11683bc74

import Definitions.hex_b4.hex_56.Def_Fig8Shooting_Demo

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : runD hd 40 X3 DA3 DB3 DC3 = some (X4, DA4, DB4, DC4) := by decide +kernel

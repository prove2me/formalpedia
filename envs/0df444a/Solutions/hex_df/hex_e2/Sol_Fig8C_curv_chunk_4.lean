-- Prove2me | solution 1 for Fig8C.curv_chunk_4
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:58:08.418541+00:00
-- url     : https://prove2.me/submissions/1f9814a3-405f-4a3c-8775-36588d800f3e

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data
import Definitions.hex_a8.hex_19.Def_Fig8Shooting_Curv

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : run hd chkCurvFar 40 X4 = some X5 := by decide +kernel

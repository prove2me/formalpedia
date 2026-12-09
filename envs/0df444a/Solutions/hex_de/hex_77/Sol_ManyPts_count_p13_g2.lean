-- Prove2me | solution 1 for ManyPts.count_p13_g2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:47:35.986923+00:00
-- url     : https://prove2.me/submissions/b358715b-1350-487a-bbad-e871a412c02f

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution : npoints [0,9,0,4,0,1] 13 = 26 := by decide

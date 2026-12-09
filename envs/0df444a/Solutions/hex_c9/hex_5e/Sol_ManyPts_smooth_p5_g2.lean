-- Prove2me | solution 1 for ManyPts.smooth_p5_g2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:47:08.032647+00:00
-- url     : https://prove2.me/submissions/6b944ef1-3e85-4c92-ba25-07c58655d5ef

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution : bezoutOK [1,0,4,0,0,0,1] [1,0,1,0,4] [0,0,0,4,0,1] 5 = true := by decide

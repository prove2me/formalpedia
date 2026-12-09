-- Prove2me | solution 1 for ManyPts.smooth_p11_g2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:47:28.602135+00:00
-- url     : https://prove2.me/submissions/76deed08-cd79-45b0-89ca-01a53c2195a4

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution : bezoutOK [9,0,8,0,2,0,1] [5,0,8,0,3] [0,4,0,2,0,5] 11 = true := by decide

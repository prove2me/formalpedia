-- Prove2me | solution 1 for ManyPts.count_p5_g1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:47:00.603617+00:00
-- url     : https://prove2.me/submissions/cc3d9783-164e-484c-b0bd-007a6655109f

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem solution : npoints [0,3,0,1] 5 = 10 := by decide

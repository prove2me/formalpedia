-- Prove2me | solution 2 for ManyPts.count_p5_g1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:48.70415+00:00
-- url     : https://prove2.me/submissions/0f2ee414-b0fc-4c48-a0f0-9bc93f85f7d8

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : npoints [0,3,0,1] 5 = 10 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

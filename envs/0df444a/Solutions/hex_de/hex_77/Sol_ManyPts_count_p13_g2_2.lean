-- Prove2me | solution 2 for ManyPts.count_p13_g2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:06.603234+00:00
-- url     : https://prove2.me/submissions/f6468a34-08d3-4468-a277-c080bb091cc4

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : npoints [0,9,0,4,0,1] 13 = 26 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

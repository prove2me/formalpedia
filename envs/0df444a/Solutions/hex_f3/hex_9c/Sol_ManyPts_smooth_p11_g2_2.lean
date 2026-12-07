-- Prove2me | solution 2 for ManyPts.smooth_p11_g2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:57:54.352079+00:00
-- url     : https://prove2.me/submissions/49508d30-b52c-44c3-b980-a00de4b3a970

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : bezoutOK [9,0,8,0,2,0,1] [5,0,8,0,3] [0,4,0,2,0,5] 11 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 2 for ManyPts.smooth_p5_g2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:57:46.483161+00:00
-- url     : https://prove2.me/submissions/354ee72f-5489-4463-b6ca-0e9a640cc7cf

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
theorem solution : bezoutOK [1,0,4,0,0,0,1] [1,0,1,0,4] [0,0,0,4,0,1] 5 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

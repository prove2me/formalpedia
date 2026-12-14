-- Prove2me | solution 4 for ManyPts.smooth_p11_g2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:15:52.388124+00:00
-- url     : https://prove2.me/submissions/745e2339-bd10-46ef-91fe-2ebcd766af4f

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : bezoutOK [9,0,8,0,2,0,1] [5,0,8,0,3] [0,4,0,2,0,5] 11 = true := by
  first | rfl | decide

-- Prove2me | solution 4 for ManyPts.smooth_p5_g2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:15:51.840305+00:00
-- url     : https://prove2.me/submissions/58149f77-824e-4e1b-a766-af9908f1cb0c

import Mathlib
import Definitions.hex_0f.hex_fb.Def_ManyPts_Hyper
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : bezoutOK [1,0,4,0,0,0,1] [1,0,1,0,4] [0,0,0,4,0,1] 5 = true := by
  first | rfl | decide

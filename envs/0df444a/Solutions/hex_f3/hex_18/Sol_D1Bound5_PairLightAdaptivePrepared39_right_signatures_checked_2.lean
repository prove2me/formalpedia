-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared39.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:09.600483+00:00
-- url     : https://prove2.me/submissions/87db62dd-3b8f-41af-b716-089f5ba1df01

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0c.hex_c3.Def_D1Bound5_SmallPairLightData39RightCached_Definitions
import Definitions.hex_3d.hex_0b.Def_D1Bound5_SmallPairLightData39Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared39.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared39.sieve x.1)) = true := by
  first | rfl | decide

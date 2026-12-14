-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared17.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:13.854415+00:00
-- url     : https://prove2.me/submissions/3b0ed1f2-32ea-4d5f-af72-6e5d8bcb6d95

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_d5.hex_b1.Def_D1Bound5_SmallPairLightData17_Definitions_001
import Definitions.hex_c0.hex_4f.Def_D1Bound5_SmallPairLightData17_Definitions_005
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared17.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared17.sieve x.1)) = true := by
  first | rfl | decide

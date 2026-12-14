-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared13.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:09.591555+00:00
-- url     : https://prove2.me/submissions/887a713a-0734-4d70-bbb5-4e67d138f590

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c3.hex_5e.Def_D1Bound5_SmallPairLightData13_Definitions_001
import Definitions.hex_3b.hex_12.Def_D1Bound5_SmallPairLightData13_Definitions_004
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared13.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared13.sieve x.1)) = true := by
  first | rfl | decide

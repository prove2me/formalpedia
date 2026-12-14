-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared6.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:34.821052+00:00
-- url     : https://prove2.me/submissions/2d641373-38f6-438f-a96e-ad514adbde7b

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_46.hex_ae.Def_D1Bound5_SmallPairLightData6RightCached_Definitions
import Definitions.hex_5b.hex_77.Def_D1Bound5_SmallPairLightData6RightVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared6.rightCached.map Prod.fst = PairLightPrepared6.rightVertices) = true := by
  first | rfl | decide

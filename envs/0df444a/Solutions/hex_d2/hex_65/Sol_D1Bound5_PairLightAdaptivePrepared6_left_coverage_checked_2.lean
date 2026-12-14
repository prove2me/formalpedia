-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared6.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:34.369484+00:00
-- url     : https://prove2.me/submissions/7cb7685c-a089-426c-946b-56d563a55647

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_11.hex_d9.Def_D1Bound5_SmallPairLightData6LeftCached_Definitions
import Definitions.hex_21.hex_17.Def_D1Bound5_SmallPairLightData6LeftVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared6.leftCached.map Prod.fst = PairLightPrepared6.leftVertices) = true := by
  first | rfl | decide

-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared33.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:25.30979+00:00
-- url     : https://prove2.me/submissions/edd9418e-81d1-4c1e-918e-1fef96dd6828

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_e3.hex_d5.Def_D1Bound5_SmallPairLightData33_Definitions_004
import Definitions.hex_82.hex_15.Def_D1Bound5_SmallPairLightData33_Definitions_005
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared33.rightCached.map Prod.fst = PairLightPrepared33.rightVertices) = true := by
  first | rfl | decide

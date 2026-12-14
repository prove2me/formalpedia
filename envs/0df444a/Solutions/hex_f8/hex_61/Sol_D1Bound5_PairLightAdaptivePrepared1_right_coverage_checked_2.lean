-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared1.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:23.371708+00:00
-- url     : https://prove2.me/submissions/0bf35c88-efa2-488c-b1d9-6dbec3ff8721

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_8c.hex_5c.Def_D1Bound5_SmallPairLightData1Right_Definitions_001
import Definitions.hex_87.hex_a8.Def_D1Bound5_SmallPairLightData1Right_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared1.rightCached.map Prod.fst = PairLightPrepared1.rightVertices) = true := by
  first | rfl | decide

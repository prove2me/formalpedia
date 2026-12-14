-- Prove2me | solution 3 for D1Bound5.PairLightAdaptivePrepared35.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:37.363286+00:00
-- url     : https://prove2.me/submissions/7b81433b-f58d-4dd8-b719-f918138d88d4

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_7f.hex_30.Def_D1Bound5_SmallPairLightData35Left_Definitions_001
import Definitions.hex_d5.hex_82.Def_D1Bound5_SmallPairLightData35Left_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared35.leftCached.map Prod.fst = PairLightPrepared35.leftVertices) = true := by
  first | rfl | decide

-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared35.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:38:01.731478+00:00
-- url     : https://prove2.me/submissions/1978d2b7-f07e-4a4f-bf4f-0d66f184014e

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_7f.hex_30.Def_D1Bound5_SmallPairLightData35Left_Definitions_001
import Definitions.hex_d5.hex_82.Def_D1Bound5_SmallPairLightData35Left_Definitions_002
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared35.leftCached.map Prod.fst = PairLightPrepared35.leftVertices) = true := by
  first | rfl | decide

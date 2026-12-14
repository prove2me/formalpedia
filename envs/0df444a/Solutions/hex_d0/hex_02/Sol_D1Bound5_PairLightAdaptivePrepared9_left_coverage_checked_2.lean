-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared9.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:34.370831+00:00
-- url     : https://prove2.me/submissions/51a70689-e584-4288-b98c-9540a86af044

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_8e.hex_e4.Def_D1Bound5_SmallPairLightData9_Definitions_001
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared9.leftCached.map Prod.fst = PairLightPrepared9.leftVertices) = true := by
  first | rfl | decide

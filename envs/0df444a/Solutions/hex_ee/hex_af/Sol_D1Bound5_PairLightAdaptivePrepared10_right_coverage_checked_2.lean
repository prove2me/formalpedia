-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared10.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:24.523663+00:00
-- url     : https://prove2.me/submissions/1ceb69d6-2b29-43c2-818d-39ba337f6866

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_8a.hex_db.Def_D1Bound5_SmallPairLightData10RightCached_Definitions
import Definitions.hex_b6.hex_0a.Def_D1Bound5_SmallPairLightData10RightVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared10.rightCached.map Prod.fst = PairLightPrepared10.rightVertices) = true := by
  first | rfl | decide

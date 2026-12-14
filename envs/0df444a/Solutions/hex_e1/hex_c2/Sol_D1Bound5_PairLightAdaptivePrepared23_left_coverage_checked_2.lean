-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared23.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:35.167839+00:00
-- url     : https://prove2.me/submissions/5ad9243f-4a99-4957-bece-ce23e37554b4

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_b8.hex_c2.Def_D1Bound5_SmallPairLightData23LeftCached_Definitions
import Definitions.hex_30.hex_01.Def_D1Bound5_SmallPairLightData23LeftVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared23.leftCached.map Prod.fst = PairLightPrepared23.leftVertices) = true := by
  first | rfl | decide

-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared7.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:37.374439+00:00
-- url     : https://prove2.me/submissions/0eb6bf3b-a5ae-4857-b618-ca5a694c1923

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_fd.hex_78.Def_D1Bound5_SmallPairLightData7RightCached_Definitions
import Definitions.hex_89.hex_06.Def_D1Bound5_SmallPairLightData7RightVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared7.rightCached.map Prod.fst = PairLightPrepared7.rightVertices) = true := by
  first | rfl | decide

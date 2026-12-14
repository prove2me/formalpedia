-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared23.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:24.529887+00:00
-- url     : https://prove2.me/submissions/25657114-754c-41bd-a3a4-7490a4cf966b

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_25.hex_b1.Def_D1Bound5_SmallPairLightData23RightCached_Definitions
import Definitions.hex_c7.hex_4f.Def_D1Bound5_SmallPairLightData23RightVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared23.rightCached.map Prod.fst = PairLightPrepared23.rightVertices) = true := by
  first | rfl | decide

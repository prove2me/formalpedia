-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared5.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:23.886434+00:00
-- url     : https://prove2.me/submissions/b7c8edd9-56c8-48e8-b2e9-7f766809c631

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_7e.hex_ff.Def_D1Bound5_SmallPairLightData5RightCached_Definitions
import Definitions.hex_1c.hex_de.Def_D1Bound5_SmallPairLightData5RightVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared5.rightCached.map Prod.fst = PairLightPrepared5.rightVertices) = true := by
  first | rfl | decide

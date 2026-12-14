-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared39.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:24.471059+00:00
-- url     : https://prove2.me/submissions/de36c306-db8b-407e-ad3f-8d332198c683

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0c.hex_c3.Def_D1Bound5_SmallPairLightData39RightCached_Definitions
import Definitions.hex_ba.hex_4f.Def_D1Bound5_SmallPairLightData39RightVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared39.rightCached.map Prod.fst = PairLightPrepared39.rightVertices) = true := by
  first | rfl | decide

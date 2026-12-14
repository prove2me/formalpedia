-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared40.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:24.617373+00:00
-- url     : https://prove2.me/submissions/7ce9b931-e617-4355-ae69-9f6ed10df49d

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_36.hex_6b.Def_D1Bound5_SmallPairLightData40_Definitions_003
import Definitions.hex_38.hex_6c.Def_D1Bound5_SmallPairLightData40_Definitions_004
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared40.rightCached.map Prod.fst = PairLightPrepared40.rightVertices) = true := by
  first | rfl | decide

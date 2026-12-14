-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared10.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:34.765496+00:00
-- url     : https://prove2.me/submissions/e5939100-d1ef-4d5b-a960-e5be143b6497

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_a5.hex_2b.Def_D1Bound5_SmallPairLightData10LeftCached_Definitions
import Definitions.hex_23.hex_7c.Def_D1Bound5_SmallPairLightData10LeftVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared10.leftCached.map Prod.fst = PairLightPrepared10.leftVertices) = true := by
  first | rfl | decide

-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared8.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:34.370487+00:00
-- url     : https://prove2.me/submissions/392c6897-1dec-4d93-b438-61b3a26a4bd0

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_48.hex_76.Def_D1Bound5_SmallPairLightData8LeftCached_Definitions
import Definitions.hex_9b.hex_46.Def_D1Bound5_SmallPairLightData8LeftVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared8.leftCached.map Prod.fst = PairLightPrepared8.leftVertices) = true := by
  first | rfl | decide

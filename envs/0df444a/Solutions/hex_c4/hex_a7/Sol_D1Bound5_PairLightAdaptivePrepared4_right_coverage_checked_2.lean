-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared4.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:34.538192+00:00
-- url     : https://prove2.me/submissions/a9d66469-9a8f-4de8-a1e1-d4bebef374cc

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c9.hex_cf.Def_D1Bound5_SmallPairLightData4RightCached_Definitions
import Definitions.hex_8c.hex_30.Def_D1Bound5_SmallPairLightData4RightVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared4.rightCached.map Prod.fst = PairLightPrepared4.rightVertices) = true := by
  first | rfl | decide

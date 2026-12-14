-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared13.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:24.609427+00:00
-- url     : https://prove2.me/submissions/3b0b616e-1d7a-4f66-bb1d-07d318688e93

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_54.hex_d8.Def_D1Bound5_SmallPairLightData13_Definitions_003
import Definitions.hex_3b.hex_12.Def_D1Bound5_SmallPairLightData13_Definitions_004
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared13.rightCached.map Prod.fst = PairLightPrepared13.rightVertices) = true := by
  first | rfl | decide

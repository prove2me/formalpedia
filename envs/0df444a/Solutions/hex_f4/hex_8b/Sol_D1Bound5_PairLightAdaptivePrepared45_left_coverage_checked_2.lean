-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared45.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:23.990837+00:00
-- url     : https://prove2.me/submissions/f08ed4a1-3732-4646-b881-27bcd45039b5

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_8d.hex_86.Def_D1Bound5_SmallPairLightData45_Definitions_001
import Definitions.hex_90.hex_99.Def_D1Bound5_SmallPairLightData45_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared45.leftCached.map Prod.fst = PairLightPrepared45.leftVertices) = true := by
  first | rfl | decide

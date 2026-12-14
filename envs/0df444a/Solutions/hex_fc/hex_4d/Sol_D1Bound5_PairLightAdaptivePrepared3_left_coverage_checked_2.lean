-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared3.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:34.444629+00:00
-- url     : https://prove2.me/submissions/c5b207a5-a8c6-483e-8a26-6113c22c40d9

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_48.hex_99.Def_D1Bound5_SmallPairLightData3Left_Definitions_001
import Definitions.hex_56.hex_8f.Def_D1Bound5_SmallPairLightData3Left_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared3.leftCached.map Prod.fst = PairLightPrepared3.leftVertices) = true := by
  first | rfl | decide

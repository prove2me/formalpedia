-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared1.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:34.446865+00:00
-- url     : https://prove2.me/submissions/08721133-5bac-4646-a05c-06207ab5ce82

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_93.hex_ac.Def_D1Bound5_SmallPairLightData1Left_Definitions_001
import Definitions.hex_76.hex_03.Def_D1Bound5_SmallPairLightData1Left_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared1.leftCached.map Prod.fst = PairLightPrepared1.leftVertices) = true := by
  first | rfl | decide

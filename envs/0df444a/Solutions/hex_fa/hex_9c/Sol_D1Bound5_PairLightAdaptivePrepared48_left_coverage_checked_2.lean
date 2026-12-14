-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared48.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:23.661739+00:00
-- url     : https://prove2.me/submissions/25375c4c-2789-4863-a355-b8f399701147

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_2f.hex_09.Def_D1Bound5_SmallPairLightData48Left_Definitions_001
import Definitions.hex_64.hex_29.Def_D1Bound5_SmallPairLightData48Left_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared48.leftCached.map Prod.fst = PairLightPrepared48.leftVertices) = true := by
  first | rfl | decide

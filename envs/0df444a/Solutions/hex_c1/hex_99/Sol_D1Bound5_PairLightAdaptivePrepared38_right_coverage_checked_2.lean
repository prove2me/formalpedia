-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared38.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:24.710723+00:00
-- url     : https://prove2.me/submissions/5a53be1c-65b2-4c5a-afc3-7c7bf32b2781

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_04.hex_bd.Def_D1Bound5_SmallPairLightData38_Definitions_003
import Definitions.hex_b4.hex_08.Def_D1Bound5_SmallPairLightData38_Definitions_004
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared38.rightCached.map Prod.fst = PairLightPrepared38.rightVertices) = true := by
  first | rfl | decide

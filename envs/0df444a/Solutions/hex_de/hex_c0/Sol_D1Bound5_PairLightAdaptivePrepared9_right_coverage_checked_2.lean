-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared9.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:23.774521+00:00
-- url     : https://prove2.me/submissions/af797a50-dfa2-4b81-95b7-3e3c49a356f1

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_4b.hex_5a.Def_D1Bound5_SmallPairLightData9_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared9.rightCached.map Prod.fst = PairLightPrepared9.rightVertices) = true := by
  first | rfl | decide

-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared7.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:34.663481+00:00
-- url     : https://prove2.me/submissions/55c208c0-67f4-4b1e-9517-42c772388ed4

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_03.hex_6a.Def_D1Bound5_SmallPairLightData7LeftCached_Definitions
import Definitions.hex_e2.hex_0e.Def_D1Bound5_SmallPairLightData7LeftVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared7.leftCached.map Prod.fst = PairLightPrepared7.leftVertices) = true := by
  first | rfl | decide

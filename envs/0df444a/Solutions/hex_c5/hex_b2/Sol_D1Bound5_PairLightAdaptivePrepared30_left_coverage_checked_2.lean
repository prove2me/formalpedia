-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared30.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:34.762167+00:00
-- url     : https://prove2.me/submissions/b4a2af2a-9e6a-47a2-a8ed-cd752777ec37

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_d1.hex_2f.Def_D1Bound5_SmallPairLightData30LeftCached_Definitions
import Definitions.hex_b8.hex_d6.Def_D1Bound5_SmallPairLightData30LeftVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared30.leftCached.map Prod.fst = PairLightPrepared30.leftVertices) = true := by
  first | rfl | decide

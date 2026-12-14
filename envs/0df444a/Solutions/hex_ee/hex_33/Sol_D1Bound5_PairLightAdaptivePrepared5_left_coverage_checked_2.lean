-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared5.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:34.610241+00:00
-- url     : https://prove2.me/submissions/92175502-951d-41b6-b384-c88e8767744a

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_90.hex_c6.Def_D1Bound5_SmallPairLightData5LeftCached_Definitions
import Definitions.hex_6f.hex_08.Def_D1Bound5_SmallPairLightData5LeftVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared5.leftCached.map Prod.fst = PairLightPrepared5.leftVertices) = true := by
  first | rfl | decide

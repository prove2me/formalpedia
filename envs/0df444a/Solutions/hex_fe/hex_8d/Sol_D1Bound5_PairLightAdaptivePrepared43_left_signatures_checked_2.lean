-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared43.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:08.720842+00:00
-- url     : https://prove2.me/submissions/899ae14f-ecdd-4f15-92f8-320afc803b14

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0b.hex_92.Def_D1Bound5_SmallPairLightData43Left_Definitions_001
import Definitions.hex_d8.hex_16.Def_D1Bound5_SmallPairLightData43Left_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared43.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared43.sieve x.1)) = true := by
  first | rfl | decide

-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared12.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:13.959235+00:00
-- url     : https://prove2.me/submissions/03c9e01a-86e7-4b43-b858-659d49761409

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_76.hex_4e.Def_D1Bound5_SmallPairLightData12_Definitions_001
import Definitions.hex_f6.hex_a6.Def_D1Bound5_SmallPairLightData12_Definitions_005
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared12.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared12.sieve x.1)) = true := by
  first | rfl | decide

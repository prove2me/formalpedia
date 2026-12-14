-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared5.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:06.733499+00:00
-- url     : https://prove2.me/submissions/9a775597-82fa-40fd-b5e4-c8543db53cb9

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_90.hex_c6.Def_D1Bound5_SmallPairLightData5LeftCached_Definitions
import Definitions.hex_3e.hex_c5.Def_D1Bound5_SmallPairLightData5Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared5.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared5.sieve x.1)) = true := by
  first | rfl | decide

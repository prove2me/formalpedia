-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared6.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:06.489953+00:00
-- url     : https://prove2.me/submissions/5e99187b-ff2c-4cf9-b718-47596abc3481

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_11.hex_d9.Def_D1Bound5_SmallPairLightData6LeftCached_Definitions
import Definitions.hex_b1.hex_aa.Def_D1Bound5_SmallPairLightData6Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared6.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared6.sieve x.1)) = true := by
  first | rfl | decide

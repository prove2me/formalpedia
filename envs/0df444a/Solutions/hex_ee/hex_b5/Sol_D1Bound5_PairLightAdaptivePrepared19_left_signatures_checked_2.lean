-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared19.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:08.319484+00:00
-- url     : https://prove2.me/submissions/c4e1f943-99d9-444a-b565-d621ed991deb

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_02.hex_e7.Def_D1Bound5_SmallPairLightData19LeftCached_Definitions
import Definitions.hex_75.hex_7b.Def_D1Bound5_SmallPairLightData19Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared19.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared19.sieve x.1)) = true := by
  first | rfl | decide

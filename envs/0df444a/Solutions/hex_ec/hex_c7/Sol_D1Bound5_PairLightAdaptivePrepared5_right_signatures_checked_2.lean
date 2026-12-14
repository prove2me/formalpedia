-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared5.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:07.746431+00:00
-- url     : https://prove2.me/submissions/4595ccd7-f4a9-4cad-8322-7fa49725080f

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_7e.hex_ff.Def_D1Bound5_SmallPairLightData5RightCached_Definitions
import Definitions.hex_3e.hex_c5.Def_D1Bound5_SmallPairLightData5Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared5.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared5.sieve x.1)) = true := by
  first | rfl | decide

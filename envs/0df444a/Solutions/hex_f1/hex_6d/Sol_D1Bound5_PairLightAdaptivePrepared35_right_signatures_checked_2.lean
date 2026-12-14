-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared35.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:09.792379+00:00
-- url     : https://prove2.me/submissions/6b9d7807-f78e-48fc-a64c-bbfe80548ba1

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_7f.hex_30.Def_D1Bound5_SmallPairLightData35Left_Definitions_001
import Definitions.hex_e3.hex_c8.Def_D1Bound5_SmallPairLightData35Right_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared35.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared35.sieve x.1)) = true := by
  first | rfl | decide

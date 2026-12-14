-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared20.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:09.750169+00:00
-- url     : https://prove2.me/submissions/0a15a869-34b9-4c48-a3e6-68bb5b8d05e6

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0a.hex_c1.Def_D1Bound5_SmallPairLightData20_Definitions_001
import Definitions.hex_a1.hex_8f.Def_D1Bound5_SmallPairLightData20_Definitions_004
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared20.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared20.sieve x.1)) = true := by
  first | rfl | decide

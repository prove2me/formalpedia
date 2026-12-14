-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared44.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:08.646541+00:00
-- url     : https://prove2.me/submissions/15fe620f-e82a-4bad-a704-41d0e9530825

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_88.hex_59.Def_D1Bound5_SmallPairLightData44_Definitions_001
import Definitions.hex_8e.hex_3e.Def_D1Bound5_SmallPairLightData44_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared44.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared44.sieve x.1)) = true := by
  first | rfl | decide

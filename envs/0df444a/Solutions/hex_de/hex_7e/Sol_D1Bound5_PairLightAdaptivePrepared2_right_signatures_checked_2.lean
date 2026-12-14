-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared2.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:07.572414+00:00
-- url     : https://prove2.me/submissions/9afa83c2-552b-42be-acd6-c108ea200d7d

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_81.hex_3c.Def_D1Bound5_SmallPairLightData2_Definitions_001
import Definitions.hex_84.hex_44.Def_D1Bound5_SmallPairLightData2_Definitions_004
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared2.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared2.sieve x.1)) = true := by
  first | rfl | decide

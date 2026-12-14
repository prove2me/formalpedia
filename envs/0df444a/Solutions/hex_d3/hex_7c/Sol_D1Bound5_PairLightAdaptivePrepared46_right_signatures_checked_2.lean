-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared46.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:13.965213+00:00
-- url     : https://prove2.me/submissions/319b42ef-9a0f-4938-b08a-30b6a928bbd8

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_6d.hex_8f.Def_D1Bound5_SmallPairLightData46Left_Definitions_001
import Definitions.hex_ff.hex_17.Def_D1Bound5_SmallPairLightData46Right_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared46.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared46.sieve x.1)) = true := by
  first | rfl | decide

-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared38.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:08.278491+00:00
-- url     : https://prove2.me/submissions/3e2f0fc6-1b9a-4174-a37d-f2303afe7bed

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_d4.hex_c6.Def_D1Bound5_SmallPairLightData38_Definitions_001
import Definitions.hex_e7.hex_fd.Def_D1Bound5_SmallPairLightData38_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared38.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared38.sieve x.1)) = true := by
  first | rfl | decide

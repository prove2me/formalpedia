-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared14.right_parallel_002_part15_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:14.453126+00:00
-- url     : https://prove2.me/submissions/25f1423a-d111-4e38-b994-7f705d9030f0

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_12.hex_f0.Def_D1Bound5_SmallPairLightData14RightCached_Definitions
import Definitions.hex_da.hex_3c.Def_D1Bound5_SmallPairLightData14RightRows_Definitions
import Definitions.hex_01.hex_a6.Def_D1Bound5_SmallPairLightData14Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared14.sieve 12
      (PairLightPrepared14.rightCached.drop 382) (PairLightPrepared14.rightRows.drop 382) = true := by
  first | rfl | decide

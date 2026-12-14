-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared14.left_parallel_002_part16_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:48:01.207301+00:00
-- url     : https://prove2.me/submissions/3ea4b1e5-5a00-4056-b44d-f12f0d7ed450

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_01.hex_f0.Def_D1Bound5_SmallPairLightData14LeftCached_Definitions
import Definitions.hex_54.hex_30.Def_D1Bound5_SmallPairLightData14LeftRows_Definitions
import Definitions.hex_01.hex_a6.Def_D1Bound5_SmallPairLightData14Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared14.sieve 12
      (PairLightPrepared14.leftCached.drop 394) (PairLightPrepared14.leftRows.drop 394) = true := by
  first | rfl | decide

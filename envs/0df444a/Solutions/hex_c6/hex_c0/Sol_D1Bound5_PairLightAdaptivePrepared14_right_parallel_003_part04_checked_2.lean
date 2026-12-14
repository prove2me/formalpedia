-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared14.right_parallel_003_part04_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:07.825039+00:00
-- url     : https://prove2.me/submissions/52b8cd70-e5ef-4038-b9d6-8a1aeb1b251f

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
      (PairLightPrepared14.rightCached.drop 465) (PairLightPrepared14.rightRows.drop 465) = true := by
  first | rfl | decide

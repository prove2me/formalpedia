-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared23.right_parallel_000_part07_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:35.722066+00:00
-- url     : https://prove2.me/submissions/b9c92a63-6a35-43fb-8bcb-1f8852dd2dbb

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_25.hex_b1.Def_D1Bound5_SmallPairLightData23RightCached_Definitions
import Definitions.hex_bf.hex_e8.Def_D1Bound5_SmallPairLightData23RightRows_Definitions
import Definitions.hex_71.hex_00.Def_D1Bound5_SmallPairLightData23Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared23.sieve 8
      (PairLightPrepared23.rightCached.drop 84) (PairLightPrepared23.rightRows.drop 84) = true := by
  first | rfl | decide

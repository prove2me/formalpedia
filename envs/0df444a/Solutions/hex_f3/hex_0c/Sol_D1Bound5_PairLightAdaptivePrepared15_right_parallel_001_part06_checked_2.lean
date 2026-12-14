-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared15.right_parallel_001_part06_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:05.605962+00:00
-- url     : https://prove2.me/submissions/29a55b06-21bb-49e3-b512-6c9b40ed1ab1

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_ff.hex_be.Def_D1Bound5_SmallPairLightData15RightCached_Definitions
import Definitions.hex_62.hex_b6.Def_D1Bound5_SmallPairLightData15RightRows_Definitions
import Definitions.hex_bc.hex_30.Def_D1Bound5_SmallPairLightData15Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared15.sieve 12
      (PairLightPrepared15.rightCached.drop 164) (PairLightPrepared15.rightRows.drop 164) = true := by
  first | rfl | decide

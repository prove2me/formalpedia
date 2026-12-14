-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared28.left_parallel_003_part14_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:48:01.288683+00:00
-- url     : https://prove2.me/submissions/09da8441-b430-4343-b518-7f3916369c50

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_62.hex_b9.Def_D1Bound5_SmallPairLightData28LeftCached_Definitions
import Definitions.hex_1f.hex_24.Def_D1Bound5_SmallPairLightData28LeftRows_Definitions
import Definitions.hex_24.hex_69.Def_D1Bound5_SmallPairLightData28Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 12
      (PairLightPrepared28.leftCached.drop 503) (PairLightPrepared28.leftRows.drop 503) = true := by
  first | rfl | decide

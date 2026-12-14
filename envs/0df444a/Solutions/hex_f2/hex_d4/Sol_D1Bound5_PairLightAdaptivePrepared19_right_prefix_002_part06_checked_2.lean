-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared19.right_prefix_002_part06_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:50:41.401277+00:00
-- url     : https://prove2.me/submissions/29239c9c-d9f7-4a47-9b9b-bf636f1073b6

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c7.hex_7d.Def_D1Bound5_SmallPairLightData19RightCached_Definitions
import Definitions.hex_a6.hex_f1.Def_D1Bound5_SmallPairLightData19RightRows_Definitions
import Definitions.hex_75.hex_7b.Def_D1Bound5_SmallPairLightData19Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared19.sieve 24
      (PairLightPrepared19.rightCached.drop 392)
      (PairLightPrepared19.rightRows.drop 392) = true := by
  first | rfl | decide

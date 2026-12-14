-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared24.right_prefix_000_part08_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:40.45198+00:00
-- url     : https://prove2.me/submissions/6ad47cb2-b5d2-4579-a56e-c343544f7aa6

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_55.hex_2d.Def_D1Bound5_SmallPairLightData24RightCached_Definitions
import Definitions.hex_c9.hex_51.Def_D1Bound5_SmallPairLightData24RightRows_Definitions
import Definitions.hex_3a.hex_4d.Def_D1Bound5_SmallPairLightData24Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared24.sieve 5
      (PairLightPrepared24.rightCached.drop 96)
      (PairLightPrepared24.rightRows.drop 96) = true := by
  first | rfl | decide

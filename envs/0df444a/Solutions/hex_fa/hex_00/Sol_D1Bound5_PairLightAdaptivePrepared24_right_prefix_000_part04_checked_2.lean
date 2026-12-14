-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared24.right_prefix_000_part04_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:50:34.886427+00:00
-- url     : https://prove2.me/submissions/ffdc64d7-da21-4ae6-abb5-e6a9ce19c7ae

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
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared24.sieve 12
      (PairLightPrepared24.rightCached.drop 48)
      (PairLightPrepared24.rightRows.drop 48) = true := by
  first | rfl | decide

-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared43.left_prefix_000_part01_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:29.790752+00:00
-- url     : https://prove2.me/submissions/56363428-9dc3-4e54-bfc9-6d6076f8e8ba

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0b.hex_92.Def_D1Bound5_SmallPairLightData43Left_Definitions_001
import Definitions.hex_d8.hex_16.Def_D1Bound5_SmallPairLightData43Left_Definitions_002
import Definitions.hex_15.hex_e1.Def_D1Bound5_SmallPairLightData43Left_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 3 PairLightPrepared43.sieve 12
      (PairLightPrepared43.leftCached.drop 12)
      (PairLightPrepared43.leftRows.drop 12) = true := by
  first | rfl | decide

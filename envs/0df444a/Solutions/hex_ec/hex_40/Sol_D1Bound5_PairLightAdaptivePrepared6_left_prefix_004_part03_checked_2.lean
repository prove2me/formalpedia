-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared6.left_prefix_004_part03_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:17.625756+00:00
-- url     : https://prove2.me/submissions/3dc53080-55d8-4c94-811c-f064d4fb221f

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_11.hex_d9.Def_D1Bound5_SmallPairLightData6LeftCached_Definitions
import Definitions.hex_db.hex_67.Def_D1Bound5_SmallPairLightData6LeftRows_Definitions
import Definitions.hex_b1.hex_aa.Def_D1Bound5_SmallPairLightData6Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared6.sieve 25
      (PairLightPrepared6.leftCached.drop 382)
      (PairLightPrepared6.leftRows.drop 382) = true := by
  first | rfl | decide

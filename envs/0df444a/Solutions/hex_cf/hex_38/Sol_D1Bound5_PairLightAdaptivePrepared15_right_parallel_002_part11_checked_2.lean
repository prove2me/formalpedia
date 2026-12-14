-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared15.right_parallel_002_part11_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:15.301544+00:00
-- url     : https://prove2.me/submissions/65bdb4ed-3d35-474f-a585-f027701e3be6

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
      (PairLightPrepared15.rightCached.drop 346) (PairLightPrepared15.rightRows.drop 346) = true := by
  first | rfl | decide

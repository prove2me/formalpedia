-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared5.left_prefix_002_part06_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:23.23021+00:00
-- url     : https://prove2.me/submissions/de10f841-c7db-42d2-a708-3cb15d023a85

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_90.hex_c6.Def_D1Bound5_SmallPairLightData5LeftCached_Definitions
import Definitions.hex_93.hex_95.Def_D1Bound5_SmallPairLightData5LeftRows_Definitions
import Definitions.hex_3e.hex_c5.Def_D1Bound5_SmallPairLightData5Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared5.sieve 18
      (PairLightPrepared5.leftCached.drop 413)
      (PairLightPrepared5.leftRows.drop 413) = true := by
  first | rfl | decide

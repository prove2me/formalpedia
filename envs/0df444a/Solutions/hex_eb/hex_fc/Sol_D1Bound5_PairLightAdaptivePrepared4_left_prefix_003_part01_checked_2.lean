-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared4.left_prefix_003_part01_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:17.418802+00:00
-- url     : https://prove2.me/submissions/ccf3056a-e3a9-4316-af4b-b0e2b7064155

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_cf.hex_d8.Def_D1Bound5_SmallPairLightData4LeftCached_Definitions
import Definitions.hex_99.hex_ed.Def_D1Bound5_SmallPairLightData4LeftRows_Definitions
import Definitions.hex_ed.hex_39.Def_D1Bound5_SmallPairLightData4Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 21
      (PairLightPrepared4.leftCached.drop 275)
      (PairLightPrepared4.leftRows.drop 275) = true := by
  first | rfl | decide

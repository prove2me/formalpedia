-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared30.right_parallel_000_part03_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:55.707284+00:00
-- url     : https://prove2.me/submissions/80c62975-845f-4d93-8b25-3521a9924e83

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_a2.hex_80.Def_D1Bound5_SmallPairLightData30RightCached_Definitions
import Definitions.hex_55.hex_47.Def_D1Bound5_SmallPairLightData30RightRows_Definitions
import Definitions.hex_8a.hex_b6.Def_D1Bound5_SmallPairLightData30Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared30.sieve 12
      (PairLightPrepared30.rightCached.drop 36) (PairLightPrepared30.rightRows.drop 36) = true := by
  first | rfl | decide

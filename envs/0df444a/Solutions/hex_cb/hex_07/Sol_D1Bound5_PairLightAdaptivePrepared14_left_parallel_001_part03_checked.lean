-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared14.left_parallel_001_part03_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:55:04.251995+00:00
-- url     : https://prove2.me/submissions/b4b0200b-de6d-45bb-8d32-4c89d6f9d572

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_01.hex_f0.Def_D1Bound5_SmallPairLightData14LeftCached_Definitions
import Definitions.hex_54.hex_30.Def_D1Bound5_SmallPairLightData14LeftRows_Definitions
import Definitions.hex_01.hex_a6.Def_D1Bound5_SmallPairLightData14Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared14
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Original heads 124 through 135, with every original tail comparison. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared14.sieve 12
      (PairLightPrepared14.leftCached.drop 124) (PairLightPrepared14.leftRows.drop 124) = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared14
end

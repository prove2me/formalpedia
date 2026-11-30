-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared9.right_prefix_000_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:21:26.862825+00:00
-- url     : https://prove2.me/submissions/f6fef3a5-8984-4162-a310-4674283e25fe

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e7.hex_7d.Def_D1Bound5_SmallPairLightAdaptiveData9_Definitions
import Definitions.hex_8e.hex_e4.Def_D1Bound5_SmallPairLightData9_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared9
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Heads 0 through 218; every head retains its entire tail. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared9.sieve 219
      rightCached000 rightRows000 = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared9
end

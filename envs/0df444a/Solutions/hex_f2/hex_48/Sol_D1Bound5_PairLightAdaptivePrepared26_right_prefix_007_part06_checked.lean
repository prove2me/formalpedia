-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared26.right_prefix_007_part06_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:12:24.830077+00:00
-- url     : https://prove2.me/submissions/9282b86c-e181-4424-be48-b1189c826c88

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_de.hex_9e.Def_D1Bound5_SmallPairLightAdaptiveData26_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared26
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Original heads 688 through 699; every full later-vertex tail retained. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 12
      (rightCached007.drop 72) (rightRows007.drop 72) = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared26
end

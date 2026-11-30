-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared8.left_prefix_006_part01_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:48:19.719975+00:00
-- url     : https://prove2.me/submissions/adbe9d7d-cd2b-433f-9fd3-f56d7eb471fd

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_48.hex_76.Def_D1Bound5_SmallPairLightData8LeftCached_Definitions
import Definitions.hex_87.hex_f6.Def_D1Bound5_SmallPairLightData8LeftRows_Definitions
import Definitions.hex_b1.hex_34.Def_D1Bound5_SmallPairLightData8Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared8
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Original heads 564 through 609, retaining complete original tails. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared8.sieve 46
      (PairLightPrepared8.leftCached.drop 564)
      (PairLightPrepared8.leftRows.drop 564) = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared8
end

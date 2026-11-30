-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared6.right_prefix_005_part01_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:20:08.095183+00:00
-- url     : https://prove2.me/submissions/093db76d-13f8-4556-b741-2a25f18ae0a2

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_46.hex_ae.Def_D1Bound5_SmallPairLightData6RightCached_Definitions
import Definitions.hex_0b.hex_ce.Def_D1Bound5_SmallPairLightData6RightRows_Definitions
import Definitions.hex_b1.hex_aa.Def_D1Bound5_SmallPairLightData6Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared6
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Original heads 514 through 562, retaining complete original tails. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared6.sieve 49
      (PairLightPrepared6.rightCached.drop 514)
      (PairLightPrepared6.rightRows.drop 514) = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared6
end

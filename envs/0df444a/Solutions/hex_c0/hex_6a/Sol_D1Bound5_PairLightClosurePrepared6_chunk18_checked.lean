-- Prove2me | solution 1 for D1Bound5.PairLightClosurePrepared6.chunk18_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:09:38.726999+00:00
-- url     : https://prove2.me/submissions/d8745203-28d7-4ad4-a2b2-cedfda680591

import Init
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_ce.hex_b2.Def_D1Bound5_SmallPairPureClosureData6Destinations_Definitions
import Definitions.hex_c6.hex_69.Def_D1Bound5_SmallPairPureClosureData6Vertices_Definitions
import Definitions.hex_6e.hex_c0.Def_D1Bound5_SmallPairPureClosureData6_Definitions

section
namespace D1Bound5.PairLightClosurePrepared6
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Both signs retain the full original global destination vertex list. -/
theorem _root_.solution :
    pairLightIndexedWitnessesPrefixBool 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 1152) (destinations.drop 1152) = true := by
  decide +kernel

end D1Bound5.PairLightClosurePrepared6
end

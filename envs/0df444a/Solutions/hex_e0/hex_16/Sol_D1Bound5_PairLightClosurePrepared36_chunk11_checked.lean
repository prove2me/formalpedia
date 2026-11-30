-- Prove2me | solution 1 for D1Bound5.PairLightClosurePrepared36.chunk11_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:49:10.340754+00:00
-- url     : https://prove2.me/submissions/1f145463-b2ef-4a2c-a905-775e77928736

import Init
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_18.hex_32.Def_D1Bound5_SmallPairPureClosureData36Destinations_Definitions
import Definitions.hex_f7.hex_ce.Def_D1Bound5_SmallPairPureClosureData36Vertices_Definitions
import Definitions.hex_c2.hex_b4.Def_D1Bound5_SmallPairPureClosureData36_Definitions

section
namespace D1Bound5.PairLightClosurePrepared36
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Both signs retain the full original global destination vertex list. -/
theorem _root_.solution :
    pairLightIndexedWitnessesPrefixBool 1 2 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 704) (destinations.drop 704) = true := by
  decide +kernel

end D1Bound5.PairLightClosurePrepared36
end

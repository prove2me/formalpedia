-- Prove2me | solution 1 for D1Bound5.PairLightClosurePrepared23.chunk04_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:33:30.866992+00:00
-- url     : https://prove2.me/submissions/6aa8bbe9-0f29-429a-bbe7-38a75149f6ea

import Init
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_64.hex_97.Def_D1Bound5_SmallPairPureClosureData23Destinations_Definitions
import Definitions.hex_11.hex_1f.Def_D1Bound5_SmallPairPureClosureData23Vertices_Definitions
import Definitions.hex_20.hex_08.Def_D1Bound5_SmallPairPureClosureData23_Definitions

section
namespace D1Bound5.PairLightClosurePrepared23
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Both signs retain the full original global destination vertex list. -/
theorem _root_.solution :
    pairLightIndexedWitnessesPrefixBool 1 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 256) (destinations.drop 256) = true := by
  decide +kernel

end D1Bound5.PairLightClosurePrepared23
end

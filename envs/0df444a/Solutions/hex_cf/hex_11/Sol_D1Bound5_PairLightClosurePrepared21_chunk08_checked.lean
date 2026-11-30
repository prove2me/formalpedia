-- Prove2me | solution 1 for D1Bound5.PairLightClosurePrepared21.chunk08_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:32:47.144829+00:00
-- url     : https://prove2.me/submissions/93aeab97-0f7d-46be-90c3-a28472a20a86

import Init
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_25.hex_7c.Def_D1Bound5_SmallPairPureClosureData21Destinations_Definitions
import Definitions.hex_a4.hex_df.Def_D1Bound5_SmallPairPureClosureData21Vertices_Definitions
import Definitions.hex_3e.hex_ff.Def_D1Bound5_SmallPairPureClosureData21_Definitions

section
namespace D1Bound5.PairLightClosurePrepared21
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Both signs retain the full original global destination vertex list. -/
theorem _root_.solution :
    pairLightIndexedWitnessesPrefixBool 1 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 512) (destinations.drop 512) = true := by
  decide +kernel

end D1Bound5.PairLightClosurePrepared21
end

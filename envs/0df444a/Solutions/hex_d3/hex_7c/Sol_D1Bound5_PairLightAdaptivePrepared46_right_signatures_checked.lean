-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared46.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:25:25.390989+00:00
-- url     : https://prove2.me/submissions/12616443-b84e-4f19-a195-7df858a58626

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_6d.hex_8f.Def_D1Bound5_SmallPairLightData46Left_Definitions_001
import Definitions.hex_ff.hex_17.Def_D1Bound5_SmallPairLightData46Right_Definitions_002

section
namespace D1Bound5.PairLightAdaptivePrepared46
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem _root_.solution :
    (PairLightPrepared46.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared46.sieve x.1)) = true := by
  decide +kernel


end D1Bound5.PairLightAdaptivePrepared46
end

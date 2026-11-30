-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared3.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:01:18.884388+00:00
-- url     : https://prove2.me/submissions/3ce8d0fb-d156-44db-8bc5-d1a99ae5c2b9

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_48.hex_99.Def_D1Bound5_SmallPairLightData3Left_Definitions_001
import Definitions.hex_56.hex_8f.Def_D1Bound5_SmallPairLightData3Left_Definitions_002

section
namespace D1Bound5.PairLightAdaptivePrepared3
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.solution :
    (PairLightPrepared3.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared3.sieve x.1)) = true := by
  decide +kernel






end D1Bound5.PairLightAdaptivePrepared3
end

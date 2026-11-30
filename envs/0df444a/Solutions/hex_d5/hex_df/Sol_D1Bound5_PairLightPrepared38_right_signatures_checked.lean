-- Prove2me | solution 1 for D1Bound5.PairLightPrepared38.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:17:24.38184+00:00
-- url     : https://prove2.me/submissions/8a3511cd-d66e-44ff-ab4c-dd15419d180a

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_d4.hex_c6.Def_D1Bound5_SmallPairLightData38_Definitions_001
import Definitions.hex_b4.hex_08.Def_D1Bound5_SmallPairLightData38_Definitions_004
import Theorems.hex_83.hex_f5.Thm_D1Bound5_PairLightAdaptivePrepared38_right_signatures_checked

section
namespace D1Bound5.PairLightPrepared38
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.solution :
    (rightCached.all fun x => decide (x.2 = pairLightCoordinateSignature sieve x.1)) = true :=
  PairLightAdaptivePrepared38.right_signatures_checked





end D1Bound5.PairLightPrepared38
end

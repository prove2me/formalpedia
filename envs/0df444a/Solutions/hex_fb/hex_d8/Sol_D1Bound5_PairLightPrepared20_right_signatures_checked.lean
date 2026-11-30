-- Prove2me | solution 1 for D1Bound5.PairLightPrepared20.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:31:01.00836+00:00
-- url     : https://prove2.me/submissions/5785ce84-337b-443a-8e59-a36e491092c6

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0a.hex_c1.Def_D1Bound5_SmallPairLightData20_Definitions_001
import Definitions.hex_a1.hex_8f.Def_D1Bound5_SmallPairLightData20_Definitions_004
import Theorems.hex_de.hex_c1.Thm_D1Bound5_PairLightAdaptivePrepared20_right_signatures_checked

section
namespace D1Bound5.PairLightPrepared20
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.solution :
    (rightCached.all fun x => decide (x.2 = pairLightCoordinateSignature sieve x.1)) = true :=
  PairLightAdaptivePrepared20.right_signatures_checked





end D1Bound5.PairLightPrepared20
end

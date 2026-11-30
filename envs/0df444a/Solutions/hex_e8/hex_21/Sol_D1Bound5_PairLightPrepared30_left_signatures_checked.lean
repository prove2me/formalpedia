-- Prove2me | solution 1 for D1Bound5.PairLightPrepared30.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:37:42.872904+00:00
-- url     : https://prove2.me/submissions/5d79940f-42bb-4b8d-a6b2-e3f1d0aa82e6

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_d1.hex_2f.Def_D1Bound5_SmallPairLightData30LeftCached_Definitions
import Definitions.hex_8a.hex_b6.Def_D1Bound5_SmallPairLightData30Sieve_Definitions
import Theorems.hex_bf.hex_fc.Thm_D1Bound5_PairLightAdaptivePrepared30_left_signatures_checked

section
namespace D1Bound5.PairLightPrepared30
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.solution :
    (leftCached.all fun x => decide (x.2 = pairLightCoordinateSignature sieve x.1)) = true :=
  PairLightAdaptivePrepared30.left_signatures_checked





end D1Bound5.PairLightPrepared30
end

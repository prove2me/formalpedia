-- Prove2me | solution 1 for D1Bound5.PairLightPrepared36.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:22:59.837306+00:00
-- url     : https://prove2.me/submissions/ecab9539-516d-48f7-aaed-ab6f2c6ca9ad

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c0.hex_16.Def_D1Bound5_SmallPairLightData36RightCached_Definitions
import Definitions.hex_cc.hex_12.Def_D1Bound5_SmallPairLightData36RightVertices_Definitions
import Theorems.hex_8b.hex_4f.Thm_D1Bound5_PairLightAdaptivePrepared36_right_coverage_checked

section
namespace D1Bound5.PairLightPrepared36
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.solution :
    decide (rightCached.map Prod.fst = rightVertices) = true :=
  PairLightAdaptivePrepared36.right_coverage_checked







end D1Bound5.PairLightPrepared36
end

-- Prove2me | solution 1 for D1Bound5.PairLightPrepared5.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:16:09.608032+00:00
-- url     : https://prove2.me/submissions/081f9700-d211-409f-8ad1-147fc5dfbb83

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_7e.hex_ff.Def_D1Bound5_SmallPairLightData5RightCached_Definitions
import Definitions.hex_1c.hex_de.Def_D1Bound5_SmallPairLightData5RightVertices_Definitions
import Theorems.hex_d3.hex_dd.Thm_D1Bound5_PairLightAdaptivePrepared5_right_coverage_checked

section
namespace D1Bound5.PairLightPrepared5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.solution :
    decide (rightCached.map Prod.fst = rightVertices) = true :=
  PairLightAdaptivePrepared5.right_coverage_checked







end D1Bound5.PairLightPrepared5
end

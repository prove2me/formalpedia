-- Prove2me | solution 1 for D1Bound5.PairLightPrepared17.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:16:27.89321+00:00
-- url     : https://prove2.me/submissions/33e4662c-4f8b-47bb-9b7d-6f87ab12fecf

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_81.hex_4b.Def_D1Bound5_SmallPairLightData17_Definitions_004
import Definitions.hex_c0.hex_4f.Def_D1Bound5_SmallPairLightData17_Definitions_005
import Theorems.hex_42.hex_01.Thm_D1Bound5_PairLightAdaptivePrepared17_right_coverage_checked

section
namespace D1Bound5.PairLightPrepared17
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.solution :
    decide (rightCached.map Prod.fst = rightVertices) = true :=
  PairLightAdaptivePrepared17.right_coverage_checked







end D1Bound5.PairLightPrepared17
end

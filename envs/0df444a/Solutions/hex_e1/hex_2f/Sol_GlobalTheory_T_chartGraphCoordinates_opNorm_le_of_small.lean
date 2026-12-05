-- Prove2me | solution 1 for GlobalTheory.T.chartGraphCoordinates_opNorm_le_of_small
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:34:14.201345+00:00
-- url     : https://prove2.me/submissions/f150f0ac-bb65-45c8-8b8e-a4dfcd3b2729

import Mathlib
import Definitions.hex_0d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartGraphCoordinatesOpNormLeOfSmall
import Mathlib
import Definitions.hex_30.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBottomLeftBlock
import Definitions.hex_ac.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartGraphCoordinatesOpNormLeOfSmallStatement
import Theorems.hex_9a.hex_35.Thm_GlobalTheory_ChartGraph_zN_graphCoord_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.ChartGraph
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (z : V (nd X)),
    (r : ℝ) ^ 2 * ‖z‖ ≤ 1 / 100 → X.zN (graphCoord X z) ≤ 1 / 50 := by
  first | exact @GlobalTheory.ChartGraph.zN_graphCoord_le | exact GlobalTheory.ChartGraph.zN_graphCoord_le | (intros; apply GlobalTheory.ChartGraph.zN_graphCoord_le <;> assumption)

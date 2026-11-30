-- Prove2me | Theorems.hex_1f.hex_b2.Thm_ReciprocityTheory_L2DbarEstimates_F_cut_ptF
-- name    : ReciprocityTheory.L2DbarEstimates.F.cut_ptF
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T10:57:07.693919+00:00
-- url     : https://prove2.me/theorems/1fb2c6a4-5d27-4ce5-aabb-4e83e118d889
-- title:
--   F: cut pt F
-- statement:
--   The F construction uses the cut pt F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/Localization/CutoffA.lean#L260-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/Localization/CutoffA.lean#L260-L263

import Definitions.hex_4d.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackStatement
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_50.hex_72.Def_ReciprocityTheory_L2DbarEstimates_Localization_CutoffA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff
noncomputable section

theorem ReciprocityTheory.L2DbarEstimates.F.cut_ptF {n : ℕ} (c : ℝ) (hc : |c| ≤ 1) (v : V n) : ‖(c : ℂ) • v‖ ^ 2 ≤ ‖v‖ ^ 2 := by sorry

-- Prove2me | Theorems.hex_25.hex_65.Thm_GlobalTheory_AdaptedChart_rescale_target
-- name    : GlobalTheory.AdaptedChart.rescale_target
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:59:33.169126+00:00
-- url     : https://prove2.me/theorems/2565d6a7-883d-48b0-a0cf-4f2c3896764b
-- title:
--   Adapted Chart: rescale target
-- statement:
--   The Adapted Chart construction uses the rescale target property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryLocalChartExists.lean#L68-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryLocalChartExists.lean#L68-L77

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_8c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryLocalChartExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.AdaptedChart
variable {D : ℕ} {Y : Type} [TopologicalSpace Y]

theorem GlobalTheory.AdaptedChart.rescale_target (ψ : OpenPartialHomeomorph Y (Fin D → ℂ)) (c : Fin D → ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hsub : ball c δ ⊆ ψ.target) : (rescale ψ c δ hδ.ne').target = ball 0 1 := by sorry

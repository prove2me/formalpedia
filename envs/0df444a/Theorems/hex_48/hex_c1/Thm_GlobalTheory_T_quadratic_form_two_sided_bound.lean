-- Prove2me | Theorems.hex_48.hex_c1.Thm_GlobalTheory_T_quadratic_form_two_sided_bound
-- name    : GlobalTheory.T.quadratic_form_two_sided_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:12.66248+00:00
-- url     : https://prove2.me/theorems/48c16147-5163-4681-8ad7-2161030fbc2b
-- title:
--   T: quadratic form two sided bound
-- statement:
--   The T construction uses the quadratic form two sided bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticFormTwoSidedBoundStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticFormTwoSidedBoundStatement.lean#L9-L10

import Mathlib
import Definitions.hex_68.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFormTwoSidedBound
import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5b.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFormTwoSidedBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quadratic_form_two_sided_bound : ∀ {e : ℕ} (F : (Fin e → ℂ) → (Fin e → ℂ) → ℝ) (S : Set (Fin e → ℂ)), IsCompact S → ContinuousOn (fun p : (Fin e → ℂ) × (Fin e → ℂ) => F p.1 p.2) (S ×ˢ Set.univ) → (∀ z ∈ S, ∀ w, w ≠ 0 → 0 < F z w) → (∀ z w (t : ℝ), F z (t • w) = t ^ 2 * F z w) → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ z ∈ S, ∀ w, δ * ∑ k, ‖w k‖ ^ 2 ≤ F z w ∧ F z w ≤ C * ∑ k, ‖w k‖ ^ 2 := by sorry

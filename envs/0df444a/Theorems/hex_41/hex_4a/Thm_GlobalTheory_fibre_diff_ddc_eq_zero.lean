-- Prove2me | Theorems.hex_41.hex_4a.Thm_GlobalTheory_fibre_diff_ddc_eq_zero
-- name    : GlobalTheory.fibre_diff_ddc_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:26:30.844218+00:00
-- url     : https://prove2.me/theorems/414aa5d7-9d50-46b1-b9ca-8e9bfc45d937
-- title:
--   Global Theory: fibre diff ddc eq zero
-- statement:
--   The Global Theory construction uses the fibre diff ddc eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcEqualDifferencePluriharmonic.lean#L34-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcEqualDifferencePluriharmonic.lean#L34-L65

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_46.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcEqualDifferencePluriharmonic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory

theorem GlobalTheory.fibre_diff_ddc_eq_zero : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (B : Set E), IsOpen B → ∀ b ∈ B, ∀ F₁ F₂ : Pt E g → ℝ, ContDiffOn ℝ ∞ F₁ (cov B g) → ContDiffOn ℝ ∞ F₂ (cov B g) → (∀ P ∈ cov B g, ∀ v w : Pt E g, ddc F₁ P v w = ddc F₂ P v w) → ContDiff ℝ ∞ (fun z : Fin g → ℂ => F₁ (b, z) - F₂ (b, z)) ∧ ∀ z a w : Fin g → ℂ, fderiv ℝ (fun y => fderiv ℝ (fun z : Fin g → ℂ => F₁ (b, z) - F₂ (b, z)) y (Complex.I • a)) z w = fderiv ℝ (fun y => fderiv ℝ (fun z : Fin g → ℂ => F₁ (b, z) - F₂ (b, z)) y (Complex.I • w)) z a := by sorry

-- Prove2me | Theorems.hex_34.hex_e1.Thm_GlobalTheory_abs_integral_sub_const_mul_le_of_split
-- name    : GlobalTheory.abs_integral_sub_const_mul_le_of_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:09:09.884053+00:00
-- url     : https://prove2.me/theorems/34e17bf8-1409-4bcf-a383-f1bfaed2fefc
-- title:
--   Global Theory: abs integral sub const mul le of split
-- statement:
--   The Global Theory construction uses the abs integral sub const mul le of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AbsIntegralSubConstMulLeOfSplit.lean#L7-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AbsIntegralSubConstMulLeOfSplit.lean#L7-L46

import Mathlib
import Definitions.hex_04.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsIntegralSubConstMulLeOfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.abs_integral_sub_const_mul_le_of_split :
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (M : Set X) (K : X → ℝ) (nr fr : X → ENNReal) (c a b e : ℝ), MeasurableSet M → Integrable K μ → (∀ x, 0 ≤ K x) → Measurable nr → 0 ≤ c → 0 ≤ a → 0 ≤ b → 0 ≤ e → (∀ x ∈ M, ENNReal.ofReal |K x - c| ≤ nr x + fr x) → ∫⁻ x in M, nr x ∂μ ≤ ENNReal.ofReal a → ∫⁻ x in M, fr x ∂μ ≤ ENNReal.ofReal b → ∫⁻ x in Mᶜ, ENNReal.ofReal (K x) ∂μ ≤ ENNReal.ofReal e → |∫ x, K x ∂μ - c * (μ Set.univ).toReal| ≤ a + b + c * (μ Mᶜ).toReal + e := by sorry

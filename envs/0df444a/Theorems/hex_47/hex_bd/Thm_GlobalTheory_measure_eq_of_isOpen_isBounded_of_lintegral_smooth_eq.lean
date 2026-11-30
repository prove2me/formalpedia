-- Prove2me | Theorems.hex_47.hex_bd.Thm_GlobalTheory_measure_eq_of_isOpen_isBounded_of_lintegral_smooth_eq
-- name    : GlobalTheory.measure_eq_of_isOpen_isBounded_of_lintegral_smooth_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:07:48.116239+00:00
-- url     : https://prove2.me/theorems/47bd7d0c-7031-534b-8546-85c2c9cc9087
-- title:
--   Global Theory: measure eq of is Open is Bounded of lintegral smooth eq
-- statement:
--   The Global Theory construction uses the measure eq of is Open is Bounded of lintegral smooth eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasureEqOfLintegralSmoothEq.lean#L7-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasureEqOfLintegralSmoothEq.lean#L7-L45

import Mathlib
import Definitions.hex_34.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureEqOfLintegralSmoothEq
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

theorem GlobalTheory.measure_eq_of_isOpen_isBounded_of_lintegral_smooth_eq {N : ℕ} (m₁ m₂ : Measure (Fin N → ℝ))
    (h : ∀ φ : (Fin N → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) → ∫⁻ x, ENNReal.ofReal (φ x) ∂m₁ = ∫⁻ x, ENNReal.ofReal (φ x) ∂m₂)
    (U : Set (Fin N → ℝ)) (hU : IsOpen U) (hb : Bornology.IsBounded U) : m₁ U = m₂ U := by sorry

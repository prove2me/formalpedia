-- Prove2me | Theorems.hex_28.hex_b6.Thm_GlobalTheory_measure_eq_of_lintegral_smooth_eq
-- name    : GlobalTheory.measure_eq_of_lintegral_smooth_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:07:50.210894+00:00
-- url     : https://prove2.me/theorems/28b64778-66a3-5508-8e72-4497a4bb2ab0
-- title:
--   Global Theory: measure eq of lintegral smooth eq
-- statement:
--   The Global Theory construction uses the measure eq of lintegral smooth eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasureEqOfLintegralSmoothEq.lean#L47-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasureEqOfLintegralSmoothEq.lean#L47-L70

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

theorem GlobalTheory.measure_eq_of_lintegral_smooth_eq :
    ∀ (N : ℕ) (m₁ m₂ : Measure (Fin N → ℝ)) [IsFiniteMeasureOnCompacts m₂],
      (∀ φ : (Fin N → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
        (∀ x, 0 ≤ φ x) → ∫⁻ x, ENNReal.ofReal (φ x) ∂m₁ = ∫⁻ x, ENNReal.ofReal (φ x) ∂m₂) →
      m₁ = m₂ := by sorry

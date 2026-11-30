-- Prove2me | Theorems.hex_09.hex_46.Thm_GlobalTheory_lintegral_complex_eq_lintegral_sqrt_mul_exp
-- name    : GlobalTheory.lintegral_complex_eq_lintegral_sqrt_mul_exp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:56:59.891212+00:00
-- url     : https://prove2.me/theorems/0946728e-9240-4724-a395-8297cd22b1e8
-- title:
--   Global Theory: lintegral complex eq lintegral sqrt mul exp
-- statement:
--   The Global Theory construction uses the lintegral complex eq lintegral sqrt mul exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LintegralComplexEqLintegralSqrtMulExp.lean#L18-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LintegralComplexEqLintegralSqrtMulExp.lean#L18-L59

import Mathlib
import Definitions.hex_a9.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ImageSqIoi
import Definitions.hex_42.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralComplexEqLintegralSqrtMulExp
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

theorem GlobalTheory.lintegral_complex_eq_lintegral_sqrt_mul_exp (ε c : ℝ) (hε : ε = 1 ∨ ε = -1)
    (g : ℂ → ENNReal) (hg : Measurable g) (h0 : g 0 = 0) :
    ∫⁻ z, g z = ∫⁻ t : ℝ, ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
      (2 : ENNReal)⁻¹ *
        g ((Real.sqrt (ε * (t - c)) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by sorry

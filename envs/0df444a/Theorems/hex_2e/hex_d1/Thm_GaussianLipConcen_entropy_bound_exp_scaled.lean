-- Prove2me | Theorems.hex_2e.hex_d1.Thm_GaussianLipConcen_entropy_bound_exp_scaled
-- name    : GaussianLipConcen.entropy_bound_exp_scaled
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:25:56.395874+00:00
-- url     : https://prove2.me/theorems/2ed1a187-006f-530b-ac9d-39380adc4c8f
-- title:
--   Gaussian Lip Concen: entropy bound exp scaled
-- statement:
--   Ent[exp(sf_c)] ≤ (s²σ²/2)·E[exp(sf_c)] via LSI.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L330-L489
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L330-L489

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function GaussianMeasure GaussianSobolev
open scoped ENNReal
open GaussianLipConcen
variable {n : ℕ}
set_option maxHeartbeats 400000

theorem GaussianLipConcen.entropy_bound_exp_scaled {f : (Fin n → ℝ) → ℝ} {σ L_lip : ℝ}
    (_ : 0 < σ)
    (hf_lip : LipschitzWith (Real.toNNReal L_lip) f)
    (hL_lip : 0 < L_lip)
    (hf_C1 : ContDiff ℝ 1 f)
    (h_grad_bound : ∀ x, GaussianLSI.gradNormSq n f x ≤ σ^2)
    (s : ℝ) :
    LogSobolev.entropy (stdGaussianPi n)
      (fun x => exp (s * (f x - ∫ y, f y ∂(stdGaussianPi n)))) ≤
    (s^2 * σ^2 / 2) * ∫ x, exp (s * (f x - ∫ y, f y ∂(stdGaussianPi n)))
      ∂(stdGaussianPi n) := by sorry

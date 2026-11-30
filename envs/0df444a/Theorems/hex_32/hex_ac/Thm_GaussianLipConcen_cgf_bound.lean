-- Prove2me | Theorems.hex_32.hex_ac.Thm_GaussianLipConcen_cgf_bound
-- name    : GaussianLipConcen.cgf_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:25:59.985169+00:00
-- url     : https://prove2.me/theorems/32ac07cb-3c5b-5f71-b729-b1ba098f82d6
-- title:
--   Gaussian Lip Concen: cgf bound
-- statement:
--   CGF bound via Herbst: cgf(f-Ef,t) ≤ t²σ²/2 for C¹ f with |∇f|²≤σ².
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L493-L764
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L493-L764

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
set_option maxHeartbeats 600000

theorem GaussianLipConcen.cgf_bound {f : (Fin n → ℝ) → ℝ} {σ L_lip : ℝ}
    (hσ : 0 < σ)
    (hf_lip : LipschitzWith (Real.toNNReal L_lip) f)
    (hL_lip : 0 < L_lip)
    (hf_C1 : ContDiff ℝ 1 f)
    (h_grad_bound : ∀ x, GaussianLSI.gradNormSq n f x ≤ σ^2)
    (hf_int : Integrable f (stdGaussianPi n))
    (t : ℝ) :
    cgf (fun x => f x - ∫ y, f y ∂(stdGaussianPi n))
        (stdGaussianPi n) t ≤ t^2 * σ^2 / 2 := by sorry

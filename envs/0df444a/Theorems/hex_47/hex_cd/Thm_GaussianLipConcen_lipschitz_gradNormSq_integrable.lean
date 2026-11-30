-- Prove2me | Theorems.hex_47.hex_cd.Thm_GaussianLipConcen_lipschitz_gradNormSq_integrable
-- name    : GaussianLipConcen.lipschitz_gradNormSq_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:25:53.892508+00:00
-- url     : https://prove2.me/theorems/47cd88be-5203-5bb4-8ed2-695484941f79
-- title:
--   Gaussian Lip Concen: lipschitz grad Norm Sq integrable
-- statement:
--   |∇f|² is integrable for C¹ Lipschitz f.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L117-L142
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L117-L142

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

theorem GaussianLipConcen.lipschitz_gradNormSq_integrable {f : (Fin n → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : LipschitzWith (Real.toNNReal L) f)
    (hf_C1 : ContDiff ℝ 1 f) :
    Integrable (fun x => GaussianLSI.gradNormSq n f x) (stdGaussianPi n) := by sorry

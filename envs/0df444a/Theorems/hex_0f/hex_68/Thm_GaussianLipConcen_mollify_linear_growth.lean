-- Prove2me | Theorems.hex_0f.hex_68.Thm_GaussianLipConcen_mollify_linear_growth
-- name    : GaussianLipConcen.mollify_linear_growth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:25:46.707103+00:00
-- url     : https://prove2.me/theorems/0f68614f-1b1e-5d19-a604-ca83084afc95
-- title:
--   Gaussian Lip Concen: mollify linear growth
-- statement:
--   |f_ε(x)| ≤ |f 0| + L√n + L‖x‖ for ε ∈ (0, 1].
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L883-L909
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L883-L909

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
open Filter Topology
open scoped NNReal Topology
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem GaussianLipConcen.mollify_linear_growth {f : 𝔼 → ℝ} {L : ℝ≥0} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hf : LipschitzWith L f) (x : 𝔼) :
    |mollify ε f x| ≤ |f 0| + L * Real.sqrt n + L * ‖x‖ := by sorry

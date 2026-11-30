-- Prove2me | Theorems.hex_2a.hex_f3.Thm_GaussianLipConcen_exp_mollify_tendsto_of_lipschitz
-- name    : GaussianLipConcen.exp_mollify_tendsto_of_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:26:04.760877+00:00
-- url     : https://prove2.me/theorems/2af3a466-27ae-52a9-a02a-8fb7981f13e1
-- title:
--   Gaussian Lip Concen: exp mollify tendsto of lipschitz
-- statement:
--   Pointwise convergence of exponentials: exp(t * f_ε(x)) → exp(t * f(x)).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L871-L875
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L871-L875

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

theorem GaussianLipConcen.exp_mollify_tendsto_of_lipschitz {f : 𝔼 → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (t : ℝ) (x : 𝔼) :
    Tendsto (fun ε => exp (t * mollify ε f x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (exp (t * f x))) := by sorry

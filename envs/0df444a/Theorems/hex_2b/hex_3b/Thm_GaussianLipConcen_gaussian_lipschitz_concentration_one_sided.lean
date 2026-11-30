-- Prove2me | Theorems.hex_2b.hex_3b.Thm_GaussianLipConcen_gaussian_lipschitz_concentration_one_sided
-- name    : GaussianLipConcen.gaussian_lipschitz_concentration_one_sided
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:26:30.962876+00:00
-- url     : https://prove2.me/theorems/2b3b59fb-09ac-5250-a6fc-5c713cc818bd
-- title:
--   Gaussian Lip Concen: gaussian lipschitz concentration one sided
-- statement:
--   P(f(X) - E[f(X)] ≥ t) ≤ exp(-t²/(2L²)) for L-Lipschitz f.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L1281-L1291
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLipConcen.lean#L1281-L1291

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

theorem GaussianLipConcen.gaussian_lipschitz_concentration_one_sided {f : 𝔼 → ℝ} {L : ℝ≥0}
    (hn : 0 < n) (hL : 0 < L) (hf : LipschitzWith L f) (t : ℝ) (ht : 0 < t) :
    let μ := stdGaussianE n
    (μ {x | t ≤ f x - ∫ y, f y ∂μ}).toReal ≤ exp (-t^2 / (2 * (L : ℝ)^2)) := by sorry

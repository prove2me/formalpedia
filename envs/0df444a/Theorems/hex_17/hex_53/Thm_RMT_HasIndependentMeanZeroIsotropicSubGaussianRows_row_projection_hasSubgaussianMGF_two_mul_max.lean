-- Prove2me | Theorems.hex_17.hex_53.Thm_RMT_HasIndependentMeanZeroIsotropicSubGaussianRows_row_projection_hasSubgaussianMGF_two_mul_max
-- name    : RMT.HasIndependentMeanZeroIsotropicSubGaussianRows.row_projection_hasSubgaussianMGF_two_mul_max
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:32:27.80909+00:00
-- url     : https://prove2.me/theorems/1753e592-7223-51e5-9a71-e7c38014ea05
-- title:
--   Has Independent Mean Zero Isotropic Sub Gaussian Rows: row projection has Subgaussian MGF two mul max
-- statement:
--   The Has Independent Mean Zero Isotropic Sub Gaussian Rows construction uses the row projection has Subgaussian MGF two mul max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2523-L2535
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2523-L2535

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]

theorem RMT.HasIndependentMeanZeroIsotropicSubGaussianRows.row_projection_hasSubgaussianMGF_two_mul_max
    {m n : ℕ} {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} {K : ℝ}
    (hA : HasIndependentMeanZeroIsotropicSubGaussianRows A μ)
    (hK_def : K = maxMatrixRowSubGaussianPsi2Norm A μ)
    (i : Fin m) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    HasSubgaussianMGF (fun ω => inner ℝ (randomMatrixRowVector A i ω) x)
      ⟨(2 * K) ^ 2, sq_nonneg (2 * K)⟩ μ := by sorry

-- Prove2me | solution 1 for RMT.fixed_unit_vector_matrix_apply_lower_tail_of_row_subgaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:28:47.014482+00:00
-- url     : https://prove2.me/submissions/8a8156e7-7efa-4957-be7a-63b3b2a297e5

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_a6.hex_44.Thm_RMT_randomVector_rowProjection_eq_toEuclideanLin
import Theorems.hex_cb.hex_4b.Thm_RMT_HasIndependentMeanZeroIsotropicSubGaussianRows_row_projection_iIndepFun
import Theorems.hex_17.hex_53.Thm_RMT_HasIndependentMeanZeroIsotropicSubGaussianRows_row_projection_hasSubgaussianMGF_two_mul_max
import Theorems.hex_50.hex_b7.Thm_RMT_HasIndependentMeanZeroIsotropicSubGaussianRows_row_projection_second_moment_one
import Theorems.hex_36.hex_2c.Thm_RMT_randomVector_norm_lower_tail_of_subgaussian_mgf_bound
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    (hm : 0 < m) {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (hA : HasIndependentMeanZeroIsotropicSubGaussianRows A μ)
    {K : ℝ} (hK_def : K = maxMatrixRowSubGaussianPsi2Norm A μ) (hK : 0 < K)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    ∀ t : ℝ, 0 < t →
      (μ {ω | √(m : ℝ) - t ≤ ‖(randomMatrix A ω).toEuclideanLin x‖}).toReal ≥
        1 - 2 * exp (-(randomVectorLowerTailConstant * t ^ 2 / K ^ 4)) := by
  let X : Fin m → Ω → ℝ :=
    fun i => fun ω => inner ℝ (randomMatrixRowVector A i ω) x
  have htail :=
    randomVector_norm_lower_tail_of_subgaussian_mgf_bound
      (μ := μ) (n := m) hm (X := X) (K := K) hK
      (by
        dsimp [X]
        exact hA.row_projection_iIndepFun x)
      (fun i => by
        dsimp [X]
        exact hA.row_projection_hasSubgaussianMGF_two_mul_max hK_def i hx)
      (fun i => by
        dsimp [X]
        exact hA.row_projection_second_moment_one i hx)
  intro t ht
  simpa [X, randomVector_rowProjection_eq_toEuclideanLin] using htail t ht
end RMT

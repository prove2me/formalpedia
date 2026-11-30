-- Prove2me | solution 1 for RMT.fixed_vector_matrix_apply_sq_sub_scaled_dim_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:59:26.403159+00:00
-- url     : https://prove2.me/submissions/550c2e64-1f3b-4792-b41b-9cba2490f583

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_c0.hex_69.Thm_RMT_randomVector_norm_sq_eq_sum_sq
import Theorems.hex_a6.hex_44.Thm_RMT_randomVector_rowProjection_eq_toEuclideanLin
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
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
    {A : Fin m → Fin n → Ω → ℝ}
    (hA_meas : ∀ i j, Measurable (A i j))
    (x : EuclideanSpace ℝ (Fin n)) :
    Measurable
      (fun ω => (m : ℝ)⁻¹ * ‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2) := by
  let X : Fin m → Ω → ℝ :=
    fun i => fun ω => inner ℝ (randomMatrixRowVector A i ω) x
  have hX_meas : ∀ i, Measurable (X i) := by
    intro i
    have hsum :
        Measurable fun ω => ∑ j : Fin n, x j * A i j ω := by
      apply Finset.measurable_sum
      intro j _
      exact (hA_meas i j).const_mul _
    convert hsum using 1
    funext ω
    dsimp [X, randomMatrixRowVector]
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    apply Finset.sum_congr rfl
    intro j _
    simp [matrixRowVector]
  have hsum_meas : Measurable fun ω => ∑ i, X i ω ^ 2 := by
    apply Finset.measurable_sum
    intro i _
    exact (hX_meas i).pow_const 2
  convert (hsum_meas.const_mul ((m : ℝ)⁻¹)).sub_const (‖x‖ ^ 2) using 1
  funext ω
  rw [show (randomMatrix A ω).toEuclideanLin x = HansonWright.randomVector X ω by
    dsimp [X]
    exact (randomVector_rowProjection_eq_toEuclideanLin A ω x).symm]
  rw [randomVector_norm_sq_eq_sum_sq]
end RMT

-- Prove2me | solution 1 for RMT.inner_sampleCovarianceDeviation_toEuclideanLin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:54:24.203987+00:00
-- url     : https://prove2.me/submissions/c8659753-73f5-4fdb-be15-f5539e69d004

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_eb.hex_a3.Thm_RMT_inner_conjTranspose_mul_self_toEuclideanLin
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ ((sampleCovarianceDeviation A).toEuclideanLin x) x =
      (m : ℝ)⁻¹ * ‖A.toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2 := by
  unfold sampleCovarianceDeviation
  change inner ℝ
      (WithLp.toLp 2 (((((m : ℝ)⁻¹ • (A.conjTranspose * A) - 1).mulVec x.ofLp)))) x =
    (m : ℝ)⁻¹ * ‖A.toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [PiLp.inner_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  have hgram :
      ∑ i : Fin n, (m : ℝ)⁻¹ *
          (((A.conjTranspose * A).mulVec x.ofLp) i) * x.ofLp i =
        (m : ℝ)⁻¹ * ‖A.toEuclideanLin x‖ ^ 2 := by
    calc
      ∑ i : Fin n, (m : ℝ)⁻¹ *
          (((A.conjTranspose * A).mulVec x.ofLp) i) * x.ofLp i
          = (m : ℝ)⁻¹ * ∑ i : Fin n,
              (((A.conjTranspose * A).mulVec x.ofLp) i) * x.ofLp i := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              ring
      _ = (m : ℝ)⁻¹ * inner ℝ ((A.conjTranspose * A).toEuclideanLin x) x := by
              congr 1
              rw [show ((A.conjTranspose * A).toEuclideanLin x) =
                WithLp.toLp 2 (((A.conjTranspose * A).mulVec x.ofLp)) by rfl]
              rw [PiLp.inner_apply]
              simp only [RCLike.inner_apply, conj_trivial]
              apply Finset.sum_congr rfl
              intro i _
              ring
      _ = (m : ℝ)⁻¹ * ‖A.toEuclideanLin x‖ ^ 2 := by
              rw [inner_conjTranspose_mul_self_toEuclideanLin]
  have hx_sq :
      ∑ i : Fin n, x.ofLp i * x.ofLp i = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    ∑ x_1 : Fin n,
        x.ofLp x_1 *
        ((m : ℝ)⁻¹ * (((A.conjTranspose * A).mulVec x.ofLp) x_1) - x.ofLp x_1)
        = ∑ i : Fin n,
            (m : ℝ)⁻¹ * (((A.conjTranspose * A).mulVec x.ofLp) i) * x.ofLp i -
          ∑ i : Fin n, x.ofLp i * x.ofLp i := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i _
            ring
    _ = (m : ℝ)⁻¹ * ‖A.toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2 := by
          rw [hgram, hx_sq]
    _ = (m : ℝ)⁻¹ * ‖A.toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2 := rfl
end RMT

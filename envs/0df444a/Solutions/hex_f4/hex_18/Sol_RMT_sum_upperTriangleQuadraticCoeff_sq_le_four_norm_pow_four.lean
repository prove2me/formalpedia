-- Prove2me | solution 1 for RMT.sum_upperTriangleQuadraticCoeff_sq_le_four_norm_pow_four
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:58:45.926529+00:00
-- url     : https://prove2.me/submissions/d7466517-2e1a-4c0d-baf1-a8a64afd5fd7

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_5b.hex_32.Thm_RMT_sum_sq_bilinear_coeff_eq_norm_mul
import Theorems.hex_a4.hex_15.Thm_RMT_upperTriangleQuadraticCoeff_sq_le_four_mul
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
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑ p : UpperTriangleIndex n, upperTriangleQuadraticCoeff x p ^ 2) ≤ 4 * ‖x‖ ^ 4 := by
  classical
  let imageUpper : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (UpperTriangleIndex n)).image (fun p => p.val)
  have hpoint :
      ∀ p : UpperTriangleIndex n,
        upperTriangleQuadraticCoeff x p ^ 2 ≤ 4 * (x p.val.2 * x p.val.1) ^ 2 :=
    upperTriangleQuadraticCoeff_sq_le_four_mul x
  have hsum_point :
      (∑ p : UpperTriangleIndex n, upperTriangleQuadraticCoeff x p ^ 2) ≤
        ∑ p : UpperTriangleIndex n, 4 * (x p.val.2 * x p.val.1) ^ 2 :=
    Finset.sum_le_sum fun p _ => hpoint p
  have hsum_image :
      (∑ q ∈ imageUpper, 4 * (x q.2 * x q.1) ^ 2) =
        ∑ p : UpperTriangleIndex n, 4 * (x p.val.2 * x p.val.1) ^ 2 := by
    simp [imageUpper, Finset.sum_image]
  have hsum_subset :
      (∑ p : UpperTriangleIndex n, 4 * (x p.val.2 * x p.val.1) ^ 2) ≤
        ∑ q : Fin n × Fin n, 4 * (x q.2 * x q.1) ^ 2 := by
    rw [← hsum_image]
    exact Finset.sum_le_univ_sum_of_nonneg (s := imageUpper)
      (f := fun q : Fin n × Fin n => 4 * (x q.2 * x q.1) ^ 2) fun q => by positivity
  have hfull :
      (∑ q : Fin n × Fin n, 4 * (x q.2 * x q.1) ^ 2) = 4 * ‖x‖ ^ 4 := by
    calc
      (∑ q : Fin n × Fin n, 4 * (x q.2 * x q.1) ^ 2)
          = 4 * ∑ q : Fin n × Fin n, (x q.2 * x q.1) ^ 2 := by
            rw [Finset.mul_sum]
      _ = 4 * (‖x‖ ^ 2 * ‖x‖ ^ 2) := by
            rw [sum_sq_bilinear_coeff_eq_norm_mul x x]
      _ = 4 * ‖x‖ ^ 4 := by ring
  exact hsum_point.trans (hsum_subset.trans_eq hfull)
end RMT

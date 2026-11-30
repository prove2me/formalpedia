-- Prove2me | solution 1 for RMT.matrixOperatorNorm_le_of_forall_unit_abs_quadratic_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:56:08.354621+00:00
-- url     : https://prove2.me/submissions/1ec39fc1-fd4e-4d41-ad72-8956b7357fc3

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_35.hex_fc.Thm_RMT_matrix_toEuclideanCLM_isSymmetric_of_isSymm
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
    (A : Matrix (Fin n) (Fin n) ℝ) (hA_symm : A.IsSymm) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 →
      |inner ℝ (A.toEuclideanLin x) x| ≤ B) :
    matrixOperatorNorm A ≤ B := by
  let T := A.toEuclideanLin.toContinuousLinearMap
  have hT_symm : T.IsSymmetric := by
    simpa [T] using matrix_toEuclideanCLM_isSymmetric_of_isSymm hA_symm
  have hray : ∀ x, |T.rayleighQuotient x| ≤ B := by
    intro x
    by_cases hx : x = 0
    · simp [T, ContinuousLinearMap.rayleighQuotient, hx, hB]
    · let c : ℝ := ‖x‖⁻¹
      have hc : c ≠ 0 := by
        simp [c, norm_ne_zero_iff.mpr hx]
      let y : EuclideanSpace ℝ (Fin n) := c • x
      have hy_norm : ‖y‖ = 1 := by
        simp [y, c, norm_smul, norm_ne_zero_iff.mpr hx]
      have hy_ray : T.rayleighQuotient y = T.rayleighQuotient x := by
        simpa [y, c] using T.rayleigh_smul x (c := c) hc
      calc
        |T.rayleighQuotient x| = |T.rayleighQuotient y| := by rw [hy_ray]
        _ = |inner ℝ (A.toEuclideanLin y) y| := by
          simp [T, ContinuousLinearMap.rayleighQuotient,
            ContinuousLinearMap.reApplyInnerSelf_apply, hy_norm]
        _ ≤ B := h y hy_norm
  unfold matrixOperatorNorm
  change ‖T‖ ≤ B
  rw [T.norm_eq_iSup_rayleighQuotient hT_symm]
  exact ciSup_le hray
end RMT

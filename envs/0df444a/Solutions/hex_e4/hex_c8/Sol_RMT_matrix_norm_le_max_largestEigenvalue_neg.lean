-- Prove2me | solution 1 for RMT.matrix_norm_le_max_largestEigenvalue_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:04:15.124241+00:00
-- url     : https://prove2.me/submissions/a68eba6c-49a3-4b1b-9c4a-8ad47306e0e9

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_e3.hex_95.Thm_RMT_MatrixBernsteinIndependent_neg
import Theorems.hex_97.hex_13.Thm_RMT_matrixLargestEigenvalue_of_isHermitian
import Theorems.hex_f2.hex_f4.Thm_LinearMap_IsSymmetric_finrank_trailingEigenSubspace
import Theorems.hex_97.hex_59.Thm_LinearMap_IsSymmetric_rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace
import Theorems.hex_3c.hex_3d.Thm_LinearMap_rayleighQuotient_toContinuousLinearMap
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply
attribute [local simp] Matrix.singularValues_toEuclideanLin
attribute [local simp] Matrix.traceRightMulLinearMap_apply


attribute [local simp] RMT.matrixLargestEigenvalue_of_isHermitian

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
namespace RMT
theorem _root_.solution {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ‖A‖ ≤ max (matrixLargestEigenvalue hn A) (matrixLargestEigenvalue hn (-A)) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let L : E →ₗ[ℝ] E := A.toEuclideanLin
  let T : E →L[ℝ] E := L.toContinuousLinearMap
  let Lneg : E →ₗ[ℝ] E := (-A).toEuclideanLin
  let Tneg : E →L[ℝ] E := Lneg.toContinuousLinearMap
  let i0 : Fin (Fintype.card (Fin n)) := ⟨0, by simpa using hn⟩
  let hLsymm : L.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let hLnegSymm : Lneg.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.neg
  let lmax : ℝ := hA.eigenvaluesToEuclideanLin i0
  let lminNeg : ℝ := hA.neg.eigenvaluesToEuclideanLin i0
  let M : ℝ := max lmax lminNeg
  have htop : hLsymm.trailingEigenSubspace finrank_euclideanSpace i0 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hLsymm.finrank_trailingEigenSubspace finrank_euclideanSpace i0]
    rw [finrank_euclideanSpace]
    simp [i0]
  have htop_neg : hLnegSymm.trailingEigenSubspace finrank_euclideanSpace i0 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hLnegSymm.finrank_trailingEigenSubspace finrank_euclideanSpace i0]
    rw [finrank_euclideanSpace]
    simp [i0]
  have hle_nonzero : ∀ {x : E}, x ≠ 0 → T.rayleighQuotient x ≤ lmax := by
    intro x hx
    have hxmem : x ∈ hLsymm.trailingEigenSubspace finrank_euclideanSpace i0 := by
      rw [htop]
      trivial
    have hle := hLsymm.rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace
      finrank_euclideanSpace i0 hxmem hx
    convert hle using 1
    · simp [LinearMap.rayleighQuotient_toContinuousLinearMap, T, L]
    · simp [lmax, Matrix.IsHermitian.eigenvaluesToEuclideanLin]
  have hle_neg_nonzero : ∀ {x : E}, x ≠ 0 → -T.rayleighQuotient x ≤ lminNeg := by
    intro x hx
    have hxmem : x ∈ hLnegSymm.trailingEigenSubspace finrank_euclideanSpace i0 := by
      rw [htop_neg]
      trivial
    have hle := hLnegSymm.rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace
      finrank_euclideanSpace i0 hxmem hx
    have hle' : Tneg.rayleighQuotient x ≤ lminNeg := by
      convert hle using 1
      · simp [LinearMap.rayleighQuotient_toContinuousLinearMap, Tneg, Lneg]
      · simp [lminNeg, Matrix.IsHermitian.eigenvaluesToEuclideanLin, Lneg]
    have hTneg_eq : Tneg = -T := by
      ext y
      simp [Tneg, Lneg, T, L]
    rw [hTneg_eq, ContinuousLinearMap.rayleighQuotient_neg_apply] at hle'
    exact hle'
  have hM_nonneg : 0 ≤ M := by
    let x0 : E := hLsymm.eigenvectorBasis finrank_euclideanSpace i0
    have hx0 : x0 ≠ 0 := by
      simpa [x0] using (hLsymm.eigenvectorBasis finrank_euclideanSpace).toBasis.ne_zero i0
    have h1 := hle_nonzero (x := x0) hx0
    have h2 := hle_neg_nonzero (x := x0) hx0
    by_cases hx : 0 ≤ T.rayleighQuotient x0
    · exact hx.trans (h1.trans (le_max_left _ _))
    · have hx' : 0 ≤ -T.rayleighQuotient x0 := by linarith
      exact hx'.trans (h2.trans (le_max_right _ _))
  have hbound : ∀ x : E, |T.rayleighQuotient x| ≤ M := by
    intro x
    by_cases hx : x = 0
    · simp [hx, ContinuousLinearMap.rayleighQuotient_apply_zero, hM_nonneg, M]
    · have hupper : T.rayleighQuotient x ≤ M := (hle_nonzero hx).trans (le_max_left _ _)
      have hnegupper : -T.rayleighQuotient x ≤ M := (hle_neg_nonzero hx).trans
        (le_max_right _ _)
      exact abs_le.mpr ⟨by linarith, hupper⟩
  have hTsymm : (T : E →ₗ[ℝ] E).IsSymmetric := by
    simpa [T, L]
  have hnormT : ‖T‖ ≤ M := by
    rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient T hTsymm]
    exact ciSup_le (by simpa [M] using hbound)
  rw [Matrix.l2_opNorm_def]
  change ‖T‖ ≤ max (matrixLargestEigenvalue hn A) (matrixLargestEigenvalue hn (-A))
  simpa [matrixLargestEigenvalue_of_isHermitian hn hA,
    matrixLargestEigenvalue_of_isHermitian hn hA.neg, T, L, M, lmax, lminNeg] using hnormT
end RMT

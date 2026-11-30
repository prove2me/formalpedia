-- Prove2me | solution 1 for RMT.mul_largestEigenvalue_le_largestEigenvalue_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:04:10.55781+00:00
-- url     : https://prove2.me/submissions/210d731e-6b3b-4831-ad6a-5ba53a7d1f1e

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_97.hex_13.Thm_RMT_matrixLargestEigenvalue_of_isHermitian
import Theorems.hex_f2.hex_f4.Thm_LinearMap_IsSymmetric_finrank_trailingEigenSubspace
import Theorems.hex_bf.hex_de.Thm_LinearMap_IsSymmetric_rayleighQuotient_eigenvectorBasis
import Theorems.hex_97.hex_59.Thm_LinearMap_IsSymmetric_rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace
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
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (l : ℝ) :
    l * matrixLargestEigenvalue hn A ≤ matrixLargestEigenvalue hn (l • A) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let L : E →ₗ[ℝ] E := A.toEuclideanLin
  let B : Matrix (Fin n) (Fin n) ℝ := l • A
  let LB : E →ₗ[ℝ] E := B.toEuclideanLin
  let i0 : Fin (Fintype.card (Fin n)) := ⟨0, by simpa using hn⟩
  let hLsymm : L.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hl_self : IsSelfAdjoint l := by
    rw [isSelfAdjoint_iff]
    simp
  have hB : B.IsHermitian := hA.smul hl_self
  let hBsymm : LB.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  let x0 : E := hLsymm.eigenvectorBasis finrank_euclideanSpace i0
  have hx0 : x0 ≠ 0 := by
    simpa [x0] using (hLsymm.eigenvectorBasis finrank_euclideanSpace).toBasis.ne_zero i0
  have htopB : hBsymm.trailingEigenSubspace finrank_euclideanSpace i0 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hBsymm.finrank_trailingEigenSubspace finrank_euclideanSpace i0]
    rw [finrank_euclideanSpace]
    simp [i0]
  have hxmem : x0 ∈ hBsymm.trailingEigenSubspace finrank_euclideanSpace i0 := by
    rw [htopB]
    trivial
  have hle := hBsymm.rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace
    finrank_euclideanSpace i0 hxmem hx0
  have hle_eig : LinearMap.rayleighQuotient LB x0 ≤ hB.eigenvaluesToEuclideanLin i0 := by
    simpa [Matrix.IsHermitian.eigenvaluesToEuclideanLin, hBsymm] using hle
  have hle' : LinearMap.rayleighQuotient LB x0 ≤ matrixLargestEigenvalue hn B := by
    simpa [matrixLargestEigenvalue_of_isHermitian hn hB, i0] using hle_eig
  have hrayleighB : LinearMap.rayleighQuotient LB x0 = l * LinearMap.rayleighQuotient L x0 := by
    unfold LinearMap.rayleighQuotient
    simp [LB, B, L, inner_smul_left]
    ring
  have hrayleighA : LinearMap.rayleighQuotient L x0 = hA.eigenvaluesToEuclideanLin i0 := by
    simpa [L, x0, Matrix.IsHermitian.eigenvaluesToEuclideanLin] using
      hLsymm.rayleighQuotient_eigenvectorBasis finrank_euclideanSpace i0
  calc
    l * matrixLargestEigenvalue hn A = l * hA.eigenvaluesToEuclideanLin i0 := by
      rw [matrixLargestEigenvalue_of_isHermitian hn hA]
    _ = LinearMap.rayleighQuotient LB x0 := by rw [hrayleighB, hrayleighA]
    _ ≤ matrixLargestEigenvalue hn B := hle'
    _ = matrixLargestEigenvalue hn (l • A) := rfl
end RMT

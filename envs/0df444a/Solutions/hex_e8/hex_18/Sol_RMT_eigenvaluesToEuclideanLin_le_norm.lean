-- Prove2me | solution 1 for RMT.eigenvaluesToEuclideanLin_le_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:03:53.843578+00:00
-- url     : https://prove2.me/submissions/ab459922-600e-4ed1-9fe0-64730a82ac27

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_97.hex_13.Thm_RMT_matrixLargestEigenvalue_of_isHermitian
import Theorems.hex_bf.hex_de.Thm_LinearMap_IsSymmetric_rayleighQuotient_eigenvectorBasis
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
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (i : Fin (Fintype.card (Fin n))) :
    hA.eigenvaluesToEuclideanLin i ≤ ‖A‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  let L : E →ₗ[ℝ] E := A.toEuclideanLin
  let T : E →L[ℝ] E := L.toContinuousLinearMap
  let hLsymm : L.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let x : E := hLsymm.eigenvectorBasis finrank_euclideanSpace i
  have hrayleigh :
      T.rayleighQuotient x = hA.eigenvaluesToEuclideanLin i := by
    simpa [LinearMap.rayleighQuotient_toContinuousLinearMap, T, L,
      Matrix.IsHermitian.eigenvaluesToEuclideanLin, x] using
      hLsymm.rayleighQuotient_eigenvectorBasis finrank_euclideanSpace i
  have hle_abs :
      hA.eigenvaluesToEuclideanLin i ≤ |hA.eigenvaluesToEuclideanLin i| :=
    le_abs_self _
  have hle_T : |hA.eigenvaluesToEuclideanLin i| ≤ ‖T‖ := by
    simpa [hrayleigh] using T.rayleighQuotient_le_norm x
  rw [Matrix.l2_opNorm_def]
  change hA.eigenvaluesToEuclideanLin i ≤ ‖T‖
  exact hle_abs.trans hle_T
end RMT

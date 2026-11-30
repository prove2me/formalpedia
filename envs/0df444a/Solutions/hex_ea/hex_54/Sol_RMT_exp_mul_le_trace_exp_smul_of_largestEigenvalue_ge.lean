-- Prove2me | solution 1 for RMT.exp_mul_le_trace_exp_smul_of_largestEigenvalue_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:04:46.864564+00:00
-- url     : https://prove2.me/submissions/8dca5107-aa7b-4a3a-9893-839fe1a8014a

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_97.hex_13.Thm_RMT_matrixLargestEigenvalue_of_isHermitian
import Theorems.hex_11.hex_85.Thm_RMT_exp_largestEigenvalue_le_trace_exp
import Theorems.hex_f6.hex_16.Thm_RMT_mul_largestEigenvalue_le_largestEigenvalue_smul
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
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {l t : ℝ}
    (hl : 0 ≤ l) (hAt : matrixLargestEigenvalue hn A ≥ t) :
    Real.exp (l * t) ≤ Matrix.trace (NormedSpace.exp (l • A)) := by
  have hlA : l * t ≤ matrixLargestEigenvalue hn (l • A) :=
    (mul_le_mul_of_nonneg_left hAt hl).trans
      (mul_largestEigenvalue_le_largestEigenvalue_smul hn hA l)
  have hl_self : IsSelfAdjoint l := by
    rw [isSelfAdjoint_iff]
    simp
  exact (Real.exp_le_exp.mpr hlA).trans
    (exp_largestEigenvalue_le_trace_exp hn (hA.smul hl_self))
end RMT

-- Prove2me | solution 1 for Matrix.norm_leftSingularVector_of_singularValues_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:42:49.629619+00:00
-- url     : https://prove2.me/submissions/47e09490-f24d-4ad4-b602-df7972c29e2f

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Theorems.hex_cb.hex_ff.Thm_Matrix_singularValues_nonneg
import Theorems.hex_93.hex_7d.Thm_Matrix_norm_apply_rightSingularVectorBasis

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution
    (A : Matrix m n 𝕜) {i : Fin (Fintype.card n)} (hi : A.singularValues i ≠ 0) :
    ‖A.leftSingularVector i‖ = 1 := by
  unfold leftSingularVector
  rw [norm_smul]
  rw [A.norm_apply_rightSingularVectorBasis i]
  have hpos : 0 < A.singularValues i := lt_of_le_of_ne' (A.singularValues_nonneg i) hi
  rw [norm_inv, RCLike.norm_ofReal, abs_of_pos hpos]
  exact inv_mul_cancel₀ hi
end Matrix

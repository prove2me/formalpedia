-- Prove2me | solution 1 for Matrix.singularQuotient_rightSingularVectorBasis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:27:39.333348+00:00
-- url     : https://prove2.me/submissions/27ae2711-ca8f-44c6-82a6-e21f3fd9730f

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_93.hex_7d.Thm_Matrix_norm_apply_rightSingularVectorBasis
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution
    (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    LinearMap.singularQuotient A.toEuclideanLin (A.rightSingularVectorBasis i) =
      A.singularValues i := by
  unfold LinearMap.singularQuotient
  rw [A.norm_apply_rightSingularVectorBasis i]
  simp
end Matrix

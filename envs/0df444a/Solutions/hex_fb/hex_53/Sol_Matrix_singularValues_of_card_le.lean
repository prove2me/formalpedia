-- Prove2me | solution 1 for Matrix.singularValues_of_card_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:25:19.788005+00:00
-- url     : https://prove2.me/submissions/bb55d154-c25a-4825-9847-4d1fc7d10727

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution (A : Matrix m n 𝕜) {i : ℕ} (hi : Fintype.card n ≤ i) :
    A.singularValues i = 0 := by
  have hfin : finrank 𝕜 (EuclideanSpace 𝕜 n) ≤ i := by
    simpa [finrank_euclideanSpace] using hi
  exact A.toEuclideanLin.singularValues_of_finrank_le hfin
end Matrix

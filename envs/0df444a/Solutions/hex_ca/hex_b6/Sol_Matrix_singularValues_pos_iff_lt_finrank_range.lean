-- Prove2me | solution 1 for Matrix.singularValues_pos_iff_lt_finrank_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:42:39.345404+00:00
-- url     : https://prove2.me/submissions/e06518e5-7eaa-4d56-b32f-af9e0e7afdef

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution (A : Matrix m n 𝕜) {i : ℕ} :
    0 < A.singularValues i ↔ i < finrank 𝕜 A.toEuclideanLin.range :=
  A.toEuclideanLin.singularValues_pos_iff_lt_finrank_range
end Matrix

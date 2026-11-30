-- Prove2me | solution 1 for Matrix.singularValues_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:05:13.374161+00:00
-- url     : https://prove2.me/submissions/8adbc458-eb05-40f2-bb11-2a953bd5e190

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution (A : Matrix m n 𝕜) (i : ℕ) : 0 ≤ A.singularValues i :=
  A.toEuclideanLin.singularValues_nonneg i
end Matrix

-- Prove2me | Theorems.hex_31.hex_9b.Thm_LefebvreLemmas_alg_improper_orthogonal_det_add_one
-- name    : LefebvreLemmas.alg_improper_orthogonal_det_add_one
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:05.909494+00:00
-- url     : https://prove2.me/theorems/319b44c9-d202-5d77-8449-d85b73fb86d5
-- title:
--   Improper orthogonal det add one
-- statement:
--   Let $A$ be a real orthogonal matrix ($AA^{\mathsf T} = I$) with $\det A = -1$. Then $\det(A + I) = 0$:
--   $-1$ is an eigenvalue of every improper orthogonal transformation.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard linear-algebra exercise on orthogonal matrices).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_improper_orthogonal_det_add_one {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A * A.transpose = 1)
    (hdet : A.det = -1) : (A + 1).det = 0 := by sorry
end LefebvreLemmas

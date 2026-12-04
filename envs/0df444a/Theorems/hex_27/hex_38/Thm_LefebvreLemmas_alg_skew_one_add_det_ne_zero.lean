-- Prove2me | Theorems.hex_27.hex_38.Thm_LefebvreLemmas_alg_skew_one_add_det_ne_zero
-- name    : LefebvreLemmas.alg_skew_one_add_det_ne_zero
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:28.992478+00:00
-- url     : https://prove2.me/theorems/2738e2d8-25af-5752-a902-ed0e82618b60
-- title:
--   Skew one add det ne zero
-- statement:
--   For every real skew-symmetric matrix $A$ ($A^{\mathsf T} = -A$), the matrix $I + A$ is invertible:
--   $\det(I + A) \neq 0$. (If $(I + A)v = 0$ then $v^{\mathsf T}v = -v^{\mathsf T}Av = 0$.) This is what makes the
--   Cayley transform $(I - A)(I + A)^{-1}$ well defined.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard lemma behind the Cayley transform of skew-symmetric matrices).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_skew_one_add_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A.transpose = -A) :
    (1 + A).det ≠ 0 := by sorry
end LefebvreLemmas

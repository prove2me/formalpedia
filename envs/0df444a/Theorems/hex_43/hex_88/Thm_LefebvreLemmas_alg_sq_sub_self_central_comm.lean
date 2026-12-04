-- Prove2me | Theorems.hex_43.hex_88.Thm_LefebvreLemmas_alg_sq_sub_self_central_comm
-- name    : LefebvreLemmas.alg_sq_sub_self_central_comm
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:28.316797+00:00
-- url     : https://prove2.me/theorems/4388944e-46df-5977-b1dc-c1974218de0e
-- title:
--   Sq sub self central comm
-- statement:
--   Let $R$ be a ring such that $x^2 - x$ lies in the centre of $R$ for every $x \in R$. Then $R$ is
--   commutative. (Linearising gives $xy + yx$ central, hence $x^2$ central, hence $x = x^2 - (x^2 - x)$ central.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (classical ring-theory exercise).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_sq_sub_self_central_comm {R : Type*} [Ring R] (h : ∀ x y : R, (x * x - x) * y = y * (x * x - x)) (a b : R) :
    a * b = b * a := by sorry
end LefebvreLemmas

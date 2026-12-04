-- Prove2me | Theorems.hex_2b.hex_a1.Thm_LefebvreLemmas_alg_fourth_power_eq_self_ring_comm
-- name    : LefebvreLemmas.alg_fourth_power_eq_self_ring_comm
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:05.332691+00:00
-- url     : https://prove2.me/theorems/2ba14461-7071-576c-9a6b-62a3fcd56515
-- title:
--   Fourth power eq self ring comm
-- statement:
--   Let $R$ be a ring with identity in which $x^4 = x$ for every $x \in R$. Then $R$ is commutative.
--   (Here $2x = 0$, $R$ has no nonzero nilpotents, $x^2 + x$ is a central idempotent, hence $xy + yx$ and then $x^2$
--   are central, and $x = (x^2 + x) - x^2$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Special case n = 4 of Jacobson's commutativity theorem: N. Jacobson, "Structure theory for algebraic algebras of bounded degree", Annals of Mathematics 46 (1945), 695-707. The elementary argument is a classical exercise.

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_fourth_power_eq_self_ring_comm {R : Type*} [Ring R] (h : ∀ x : R, x ^ 4 = x) (a b : R) : a * b = b * a := by sorry
end LefebvreLemmas

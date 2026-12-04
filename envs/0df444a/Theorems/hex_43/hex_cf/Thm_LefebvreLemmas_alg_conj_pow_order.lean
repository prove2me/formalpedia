-- Prove2me | Theorems.hex_43.hex_cf.Thm_LefebvreLemmas_alg_conj_pow_order
-- name    : LefebvreLemmas.alg_conj_pow_order
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:05.237583+00:00
-- url     : https://prove2.me/theorems/43cf37a8-65d0-54f5-a682-d28d0ea1d367
-- title:
--   Conj pow order
-- statement:
--   Let $G$ be a group and $a, b \in G$ with $a^m = 1$ and $a b a^{-1} = b^k$, where $k \ge 1$.
--   Then $b^{k^m - 1} = 1$. (By induction $a^j b a^{-j} = b^{k^j}$; take $j = m$.)
--   For instance $a^3 = 1$, $aba^{-1} = b^2$ forces $b^7 = 1$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (classical group-theory exercise; e.g. the case a^5 = 1, aba^{-1} = b^2 giving b^31 = 1 is a standard textbook problem).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_conj_pow_order {G : Type*} [Group G] (a b : G) (k m : ℕ) (hk : 1 ≤ k)
    (ha : a ^ m = 1) (hab : a * b * a⁻¹ = b ^ k) : b ^ (k ^ m - 1) = 1 := by sorry
end LefebvreLemmas

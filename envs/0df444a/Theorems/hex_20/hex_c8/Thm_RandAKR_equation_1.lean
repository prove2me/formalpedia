-- Prove2me | Theorems.hex_20.hex_c8.Thm_RandAKR_equation_1
-- name    : RandAKR.equation_1
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:23:11.166565+00:00
-- url     : https://prove2.me/theorems/20c84c59-0c7c-5acb-b9ad-27587265134b
-- title:
--   Equation (1) — the column threshold bound $3T\ge(q+1)/2$
-- statement:
--   Let $g$ be a nontrivial increasing property of bipartite graphs with $p$ rows and $q$ columns, $p\le q$, and let $T=R_{1/3}(g)$. Let $j$ be the least number of full columns sufficient for acceptance when all other columns are empty. Then
--   $$3T\ \ge\ \max\{\,j,\ q-j+1\,\}\ \ge\ \frac{q+1}2 .$$
--
--   This proves the $\Omega(q)$ half of Theorem 2 and also shows that $T=o(p\sqrt q)$ forces $\sqrt q=o(p)$.
--
--   **Formalization Note** Since $g$ is nontrivial and increasing, $1\le j\le q$, so the subtraction $q-j$ is exact.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 8, Section 6, eq. (1)

import Mathlib
import Definitions.hex_ea.hex_55.Def_RandAKR_Bipartite

namespace RandAKR
theorem equation_1 {p q : ℕ} (hpq : p ≤ q) (g : Set (Fin p × Fin q) → Bool)
    (hprop : IsBipartiteProperty g) (hmono : Monotone g) (hnt : IsNontrivial g) (j : ℕ)
    (hj : IsLeast {k | ∃ J : Finset (Fin q), J.card = k ∧ g {c | c.2 ∈ J} = true} j) :
    max j (q - j + 1) ≤ 3 * R g ∧ ((q : ℝ) + 1) / 2 ≤ (max j (q - j + 1) : ℕ) := by sorry
end RandAKR

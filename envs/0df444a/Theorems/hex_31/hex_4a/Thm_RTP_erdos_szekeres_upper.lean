-- Prove2me | Theorems.hex_31.hex_4a.Thm_RTP_erdos_szekeres_upper
-- name    : RTP.erdos_szekeres_upper
-- status  : Proved
-- author  : @LG
-- created : 2026-12-06T14:53:01.364487+00:00
-- url     : https://prove2.me/theorems/314ae297-2e78-5069-9ad0-2d2e1b7c1114
-- title:
--   Erdős–Szekeres (1935): $R(k,k) \le \binom{2k-2}{k-1}$
-- statement:
--   **Milestone 1.** Every simple graph on `n` vertices with $\binom{2k-2}{k-1} \le n$ contains a clique on `k` vertices or an independent set on `k` vertices.
--
--   This is the upper bound on diagonal Ramsey numbers: no Ramsey graph for `k` exists above $\binom{2k-2}{k-1}$ vertices, proved by the classical induction on `k`. It caps the extremal side of the mission: below this bound Ramsey graphs may exist (Milestone 2), above it they cannot.
-- source:
--   P. Erdos and A. Szekeres, "A combinatorial problem in geometry", Compositio Mathematica 2 (1935), 463-470, http://www.numdam.org/item/CM_1935__2__463_0/.

import Definitions.hex_07.hex_6c.Def_RTP_Ramsey

namespace RTP

/-- **Erdős–Szekeres (1935): the upper bound on diagonal Ramsey numbers.** Every graph
on at least $\binom{2k-2}{k-1}$ vertices contains a clique or an independent set on `k`
vertices. Equivalently, $R(k,k) \le \binom{2k-2}{k-1}$: no Ramsey graph for `k` exists
above that many vertices. -/
theorem erdos_szekeres_upper (k n : ℕ) (G : SimpleGraph (Fin n))
    (h : Nat.choose (2 * k - 2) (k - 1) ≤ n) :
    (∃ S : Finset (Fin n), IsKClique k G S) ∨ (∃ S : Finset (Fin n), IsKIndepSet k G S) := by
  sorry

end RTP

-- Prove2me | Theorems.hex_0b.hex_32.Thm_ChenCapacityTerminals_Exact_rounds_stop_by_d
-- name    : ChenCapacityTerminals.Exact.rounds_stop_by_d
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:50:31.745469+00:00
-- url     : https://prove2.me/theorems/0b3201de-98f1-4771-8eb7-aa19f24770cb
-- title:
--   Merge rounds stop by round $d$
-- statement:
--   This is the stopping bound for the merge rounds of Section 2.1.
--
--   Run the merge rounds on an $n$-vertex network with parameter $d\ge 1$. Let $\mathrm{parts}(j)$ be the number of parts after $j$ rounds, so $\mathrm{parts}(0)\le n$, and let $N_j$ be the number of source nodes of the condensation formed by a genuine union in round $j$. Each genuine union lowers the number of parts by at least one, so
--   $$
--   \mathrm{parts}(j+1)+N_j\le \mathrm{parts}(j).
--   $$
--   A round *fails* the stopping test when $N_j>\lfloor n/d\rfloor$. If rounds $0,\dots,i-1$ all fail and at least one part remains after round $i$, then
--   $$
--   i<d.
--   $$
--   So the algorithm stops by round $d$: the first $d$ rounds cannot all fail, since that would form more than $n$ genuine unions.
--
--   **Formalization Note** The two sequences are arbitrary natural-number functions satisfying the stated inequalities; the theorem is the counting core of the round bound.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (STOC 2027 paper 665), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/665.pdf, Section 2.1, pp. 3-4: 'If the first d rounds all failed the test they would form more than n genuine unions. Thus the algorithm stops by round d.'

import Mathlib.Tactic

theorem ChenCapacityTerminals.Exact.rounds_stop_by_d (n d i : ℕ) (hd : 1 ≤ d) (parts NS : ℕ → ℕ)
    (h0 : parts 0 ≤ n) (hc : ∀ j < i, parts (j + 1) + NS j ≤ parts j) (hpos : 1 ≤ parts i)
    (hfail : ∀ j < i, n / d < NS j) : i < d := by sorry

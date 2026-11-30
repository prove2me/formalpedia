-- Prove2me | Theorems.hex_22.hex_f7.Thm_ChenCapacityTerminals_Exact_Intro_sparse_three_halves
-- name    : ChenCapacityTerminals.Exact.Intro.sparse_three_halves
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:04:50.473134+00:00
-- url     : https://prove2.me/theorems/22f7e0f8-6159-5806-8d94-e67f2ddab96a
-- title:
--   Sparse graphs: $m\le cn$ gives $(m+n)^{1+\varepsilon}\sqrt n\le(c+1)^{1+\varepsilon}n^{3/2+\varepsilon}$
-- statement:
--   This makes explicit the sparse-graph specialization of the running time in the introduction of the source: "In particular, for $m=O(n)$ our time is $n^{3/2+o(1)}$." The main bound of Theorem 1.1 is $(m+n)^{1+o(1)}\sqrt n$, and the total size of all fixed-pair flow instances is $\tilde O((m+n)\sqrt n)$.
--
--   Let $n\ge1$ be the number of vertices and $m\ge0$ the number of arcs. Suppose $m\le c\,n$ for a constant $c\ge0$, and let $\varepsilon\ge0$ stand for the $o(1)$ in the exponent. Then:
--   1. the time bound specializes as
--   $$
--   (m+n)^{1+\varepsilon}\sqrt n\ \le\ (c+1)^{1+\varepsilon}\,n^{3/2+\varepsilon} ;
--   $$
--   2. the size bound specializes as
--   $$
--   (m+n)\sqrt n\ \le\ (c+1)\,n^{3/2} .
--   $$
--
--   Since $(c+1)^{1+\varepsilon}$ is a constant for bounded $\varepsilon$, item 1 is the statement that $(m+n)^{1+o(1)}\sqrt n=n^{3/2+o(1)}$ on sparse graphs. Item 2 gives the corresponding $\tilde O(n^{3/2})$ total flow-instance size.
--
--   **Formalization Note.** All quantities are real numbers, and powers with real exponents are `Real.rpow`. The $o(1)$ is an explicit exponent $\varepsilon\ge0$, and $m=O(n)$ is the explicit hypothesis $m\le c\,n$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 1, after the comparison table (p. 2: 'In particular, for m = O(n) our time is n^{3/2+o(1)}'); Theorem 1.1 bounds (m+n)^{1+o(1)} sqrt(n) time and O~((m+n) sqrt(n)) total instance size (p. 1).

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.Intro

theorem sparse_three_halves (n m c ε : ℝ) (hn : 1 ≤ n) (hm0 : 0 ≤ m) (hc : 0 ≤ c) (hmc : m ≤ c * n) (hε : 0 ≤ ε) :
    (m + n) ^ (1 + ε) * Real.sqrt n ≤ (c + 1) ^ (1 + ε) * n ^ (3 / 2 + ε) ∧
    (m + n) * Real.sqrt n ≤ (c + 1) * n ^ (3 / 2 : ℝ) := by sorry

end ChenCapacityTerminals.Exact.Intro

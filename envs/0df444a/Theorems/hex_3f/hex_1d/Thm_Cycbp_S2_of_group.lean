-- Prove2me | Theorems.hex_3f.hex_1d.Thm_Cycbp_S2_of_group
-- name    : Cycbp.S2_of_group
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:33:25.878281+00:00
-- url     : https://prove2.me/theorems/3f1ddcfd-7e2b-5cc6-8086-55fc87e84895
-- title:
--   A membership criterion for the set $S_2$
-- statement:
--   Let $k \ge 5$ and let $S_2$ (`Cycbp.S2`) is the set of natural numbers $e \ge 1$ for which there are natural numbers $s, p, q$ with $p + q + s = k - 1$ and $e + q = s(k-1) + p$ (equivalently $e = s(k-1) + (p - q)$).
--
--   Let $e, a, c$ be natural numbers with $a + c \le k - 2$ and
--
--   $$
--   e + a(k-2) + c\,k = (k-1)^2 .
--   $$
--
--   Then $e \in S_2$.
--
--   In other words, subtracting from $(k-1)^2$ at most $k-2$ copies in total of the generators $k-2$ and $k$ leaves an element of $S_2$. This is used to split a difference $y - x$ into a sum of elements of $S_2$ when exhibiting edges of $P_n^i$, the graph after $i$ rounds of the $C_k$-process started from the path $P_n$. This is a step in the analysis of the $C_k$-process started from a path, which culminates in the formula $\tau_k(P_n) = \lceil \log_{k-1}(n + k^2 - 4k + 2)\rceil$ for odd $k \ge 5$ and $n \ge 2k-2$, the value appearing in the odd case of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem S2_of_group {k e a c : ℕ} (hk5 : 5 ≤ k) (hac : a + c ≤ k - 2)
    (he : e + a * (k - 2) + c * k = (k - 1) ^ 2) : S2 k e := by sorry

end Cycbp

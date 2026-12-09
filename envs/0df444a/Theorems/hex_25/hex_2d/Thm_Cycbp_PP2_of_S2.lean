-- Prove2me | Theorems.hex_25.hex_2d.Thm_Cycbp_PP2_of_S2
-- name    : Cycbp.PP2_of_S2
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:33:13.957664+00:00
-- url     : https://prove2.me/theorems/252d6f8d-2bdc-5bdf-8fc0-bf17c5dfa97a
-- title:
--   Differences in $S_2$ are edges of $P_n^2$
-- statement:
--   Let $k \ge 5$ be odd and let $n \ge 2(k-1)$. Here $P_n$ is the path graph on the vertices $0, 1, \dots, n-1$ with edges $\{j, j+1\}$, and $P_n^i$ (`Cycbp.PP k n i`) is the graph obtained after $i$ rounds of the $C_k$-bootstrap process started from $P_n$; one round adds, simultaneously, every pair of distinct vertices joined by a simple path on exactly $k$ vertices; and $S_2$ (`Cycbp.S2`) is the set of natural numbers $e \ge 1$ for which there are natural numbers $s, p, q$ with $p + q + s = k - 1$ and $e + q = s(k-1) + p$ (equivalently $e = s(k-1) + (p - q)$).
--
--   For all vertices $x < y$ in $\{0, \dots, n-1\}$ with $y - x \in S_2$,
--
--   $$
--   xy \in E(P_n^2).
--   $$
--
--   This describes enough edges of the second round to serve as building blocks for later rounds. This is a step in the analysis of the $C_k$-process started from a path, which culminates in the formula $\tau_k(P_n) = \lceil \log_{k-1}(n + k^2 - 4k + 2)\rceil$ for odd $k \ge 5$ and $n \ge 2k-2$, the value appearing in the odd case of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem PP2_of_S2 {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n)
    {x y : Fin n} (hxy : x.val < y.val) (h : S2 k (y.val - x.val)) : (PP k n 2).Adj x y := by sorry

end Cycbp

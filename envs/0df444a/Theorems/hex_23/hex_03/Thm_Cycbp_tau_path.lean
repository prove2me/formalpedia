-- Prove2me | Theorems.hex_23.hex_03.Thm_Cycbp_tau_path
-- name    : Cycbp.tau_path
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:34:38.962266+00:00
-- url     : https://prove2.me/theorems/2303ebfd-dc02-5c1c-b78b-2266c8383d42
-- title:
--   Running time of the $C_k$-process on a path: $\tau_k(P_n) = \lceil \log_{k-1}(n + k^2 - 4k + 2)\rceil$
-- statement:
--   Let $k \ge 5$ be odd and let $n \ge 2(k-1)$. Let $P_n$ be the path graph on the vertices $0, \dots, n-1$ with edges $\{j, j+1\}$. Consider the $C_k$-bootstrap process (`Cycbp.proc`): starting from $G_0 = G$, the graph $G_{i+1}$ is obtained from $G_i$ by adding, simultaneously, every pair $xy$ of distinct vertices that are joined in $G_i$ by a simple path on exactly $k$ vertices (so that the new edge completes a copy of the cycle $C_k$); the running time $\tau_k(G)$ (`Cycbp.runTime`) is the least $i$ with $G_i = G_{i+1}$. Let $F = F(k) = k^2 - 4k + 2$ and $r(n,k)$ (`Cycbp.r`) is the least natural number $\rho$ with $n + F \le (k-1)^\rho$, i.e. $r(n,k) = \lceil \log_{k-1}(n + k^2 - 4k + 2) \rceil$. Then
--
--   $$
--   \tau_k(P_n) = r(n,k) = \bigl\lceil \log_{k-1}(n + k^2 - 4k + 2) \bigr\rceil .
--   $$
--
--   Since the path is an $n$-vertex graph whose running time equals the value in the odd case of Theorem 1.2 of Fabian, Morris and Szabó, this result shows that this value is attained. It is the conclusion of the analysis of the $C_k$-process started from a path in the Lean proof of that theorem.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem tau_path {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n) :
    runTime k (pathGraph n) = r n k := by sorry

end Cycbp

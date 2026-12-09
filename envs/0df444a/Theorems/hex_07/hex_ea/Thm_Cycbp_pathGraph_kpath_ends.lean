-- Prove2me | Theorems.hex_07.hex_ea.Thm_Cycbp_pathGraph_kpath_ends
-- name    : Cycbp.pathGraph_kpath_ends
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:31:00.185263+00:00
-- url     : https://prove2.me/theorems/07eadf54-5294-55ef-901d-c44ea6063e5d
-- title:
--   The ends of a $k$-vertex path in $P_n$ differ by $k-1$
-- statement:
--   Let $k \ge 2$ and $n$ be natural numbers, and let $P_n$ be the path graph on the vertices $0, 1, \dots, n-1$ with edges $\{j, j+1\}$. Let $x, y$ be vertices of $P_n$ such that $P_n$ contains a simple path on exactly $k$ vertices (with $k-1$ edges) from $x$ to $y$. Then
--
--   $$
--   y = x + (k-1) \quad\text{or}\quad x = y + (k-1).
--   $$
--
--   So a path on $k$ vertices in $P_n$ runs straight along $P_n$. This is a step in describing the first round of the $C_k$-process started from $P_n$; the analysis of that process leads to the formula $\tau_k(P_n) = \lceil \log_{k-1}(n + k^2 - 4k + 2)\rceil$ for odd $k \ge 5$ and $n \ge 2k-2$, as in the odd case of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem pathGraph_kpath_ends {k n : ℕ} (hk : 2 ≤ k) {x y : Fin n}
    (h : HasKPath (pathGraph n) k x y) :
    y.val = x.val + (k - 1) ∨ x.val = y.val + (k - 1) := by sorry

end Cycbp

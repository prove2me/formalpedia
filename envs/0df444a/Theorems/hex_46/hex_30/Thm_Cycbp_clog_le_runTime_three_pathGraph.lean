-- Prove2me | Theorems.hex_46.hex_30.Thm_Cycbp_clog_le_runTime_three_pathGraph
-- name    : Cycbp.clog_le_runTime_three_pathGraph
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:40:13.076431+00:00
-- url     : https://prove2.me/theorems/4630681a-2b24-54d5-a763-2822347273bc
-- title:
--   The path $P_n$ needs at least $\lceil\log_2(n-1)\rceil$ rounds of the triangle process
-- statement:
--   Let $n\ge 0$ and let $P_n$ be the path graph on the vertices $0,1,\dots,n-1$, in which $j$ and $j+1$ are adjacent for $0\le j<n-1$. Consider the triangle process started at $G_0=P_n$ (the path-based $C_3$-process): $G_{i+1}$ is obtained from $G_i$ by adding, simultaneously, every pair $xy$ with $x\neq y$ such that $G_i$ contains a path $x\,z\,y$ on three vertices. Let $\tau_3(P_n)$ (`Cycbp.runTime 3 (pathGraph n)`) be its running time, the least $i\ge0$ with $G_i=G_{i+1}$. Then
--
--   $$
--   \lceil \log_2 (n-1) \rceil \le \tau_3(P_n),
--   $$
--
--   where the left-hand side means the least integer $t\ge 0$ with $n-1\le 2^t$ (`Nat.clog 2 (n - 1)`, with truncated subtraction, so it is $0$ when $n\le 2$).
--
--   This is the lower bound in the case $k=3$ of Theorem 1.2: combined with the upper bound valid for every graph on $n$ vertices, it shows that the maximum running time of the triangle process on $n$ vertices equals $\lceil\log_2(n-1)\rceil$ (the folklore argument recalled in the paper).
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic
import Mathlib

namespace Cycbp

open SimpleGraph

theorem clog_le_runTime_three_pathGraph (n : ℕ) :
    Nat.clog 2 (n - 1) ≤ runTime 3 (pathGraph n) := by sorry

end Cycbp

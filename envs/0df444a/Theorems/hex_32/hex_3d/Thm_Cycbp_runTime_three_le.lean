-- Prove2me | Theorems.hex_32.hex_3d.Thm_Cycbp_runTime_three_le
-- name    : Cycbp.runTime_three_le
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:39:32.481048+00:00
-- url     : https://prove2.me/theorems/323dcc39-3a62-52bb-8956-d8ab89651bf5
-- title:
--   The triangle process on $n$ vertices stops within $\lceil\log_2(n-1)\rceil$ rounds
-- statement:
--   Let $n\ge 0$ and let $G$ be any simple graph on the vertex set $\{0,1,\dots,n-1\}$. Let $(G_i)_{i\ge 0}$ be the triangle process (the path-based $C_3$-process, `Cycbp.proc 3`): starting from $G_0=G$, the graph $G_{i+1}$ is obtained from $G_i$ by adding, simultaneously, every pair $xy$ with $x\neq y$ such that $G_i$ contains a path $x\,z\,y$ on three vertices, and let $\tau_3(G)$ (`Cycbp.runTime 3 G`) be its running time, the least $i\ge 0$ with $G_i=G_{i+1}$. Then
--
--   $$
--   \tau_3(G) \le \lceil \log_2 (n-1) \rceil ,
--   $$
--
--   where the right-hand side means the least integer $t\ge 0$ with $n-1\le 2^t$ (`Nat.clog 2 (n - 1)`, with truncated subtraction, so the bound is $0$ when $n\le 2$).
--
--   This is the upper bound in the case $k=3$ of Theorem 1.2: combined with the matching lower bound attained by the path on $n$ vertices, it shows that the maximum running time of the triangle process on $n$ vertices is exactly $\lceil\log_2(n-1)\rceil$ (the folklore argument recalled in the paper).
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

theorem runTime_three_le (n : ℕ) (G : SimpleGraph (Fin n)) :
    runTime 3 G ≤ Nat.clog 2 (n - 1) := by sorry

end Cycbp

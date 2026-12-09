-- Prove2me | Theorems.hex_0a.hex_7f.Thm_Cycbp_orderk_le
-- name    : Cycbp.orderk_le
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:30:20.400904+00:00
-- url     : https://prove2.me/theorems/0a7f6acf-b85e-5012-900d-c69e88f9c7a9
-- title:
--   Running time on exactly $k$ vertices is at most $(k+1)/2$ for odd $k \ge 5$
-- statement:
--   Let $k \ge 5$ be odd, let $V$ be a finite set with exactly $k$ elements and let $G$ be any simple graph on $V$. Consider the $C_k$-bootstrap process (`Cycbp.proc`): starting from $G_0 = G$, the graph $G_{i+1}$ is obtained from $G_i$ by adding, simultaneously, every pair $xy$ of distinct vertices that are joined in $G_i$ by a simple path on exactly $k$ vertices (so that the new edge completes a copy of the cycle $C_k$); the running time $\tau_k(G)$ (`Cycbp.runTime`) is the least $i$ with $G_i = G_{i+1}$. Then
--
--   $$
--   \tau_k(G) \le \frac{k+1}{2}.
--   $$
--
--   (Since $k$ is odd, $(k+1)/2$ is an integer.) No connectivity assumption is made on $G$.
--
--   This bound on graphs with exactly $k$ vertices is used in the upper bound for odd $k$: a connected component of size exactly $k$ evolves independently and stabilises within $(k+1)/2$ rounds. It is a support lemma in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

theorem orderk_le {V : Type u} [Fintype V] (hk5 : 5 ≤ k) (hko : k % 2 = 1) (G : SimpleGraph V)
    (hV : Fintype.card V = k) : runTime k G ≤ (k + 1) / 2 := by sorry

end Cycbp

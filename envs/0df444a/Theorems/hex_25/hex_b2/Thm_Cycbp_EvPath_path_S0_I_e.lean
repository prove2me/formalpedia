-- Prove2me | Theorems.hex_25.hex_b2.Thm_Cycbp_EvPath_path_S0_I_e
-- name    : Cycbp.EvPath.path_S0_I_e
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:45:54.574024+00:00
-- url     : https://prove2.me/theorems/25b2aab2-067f-5f77-9168-d9ea794676e8
-- title:
--   A $k$-vertex path in $P_n^1$ for a difference $p-q$, case $q\le x+1$
-- statement:
--   Let $k\ge 4$ and $n$ be natural numbers. Let $P_n$ be the path graph on the vertices $0,1,\dots,n-1$, with edges $\{j,j+1\}$, and let $P_n^i$ denote the graph obtained from $P_n$ after $i$ rounds of the $C_k$-bootstrap process (one round adds every non-edge $xy$, $x\ne y$, whose ends are joined by a path on exactly $k$ vertices of the current graph).
--
--   Let $x,y\in\{0,\dots,n-1\}$ and let $p,q$ be natural numbers with $q\ge 1$, $p+q=k-1$ and $q+1<p$. Suppose
--
--   $$
--   y+q=x+p,\qquad q\le x+1,\qquad x+(k-1)+1<n .
--   $$
--
--   Then $P_n^1$ contains a simple path on exactly $k$ vertices from $x$ to $y$ (`Cycbp.HasKPath (PP k n 1) k x y`).
--
--   So $y-x=p-q\ge 2$ with $p+q=k-1$ (the case $s=0$ of the round-two set $S_2$), and this lemma covers the situation where $x$ is not too close to the left end, $q\le x+1$, and there is room on the right.
--
--   This is a building block for the even-$k$ analysis of the process on a path: it feeds the result that $xy\in E(P_n^i)$ whenever $(k-1)^i-(y-x)\in\Sigma_k$, which in the Lean proof plays the role of Proposition 6.6 of Fabian, Morris and Szabó for even $k$ and is used for the bipartite far case of the even upper bound $M_{C_k}(n)\le\lceil\log_{k-1}(2n+k^2-5k)\rceil$ (Theorem 1.2). Together with its companion for $x+1<q$, it handles the $s=0$ witnesses for round two.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound

namespace Cycbp

open SimpleGraph

namespace EvPath

theorem path_S0_I_e {k n : ℕ} (hk : 4 ≤ k) {x y : Fin n} {p q : ℕ} (hq : 1 ≤ q)
    (hpq : p + q = k - 1) (he : y.val + q = x.val + p) (hpq2 : q + 1 < p)
    (hl : q ≤ x.val + 1) (hr : x.val + (k - 1) + 1 < n) : HasKPath (PP k n 1) k x y := by sorry

end EvPath

end Cycbp

-- Prove2me | Theorems.hex_1f.hex_b6.Thm_Cycbp_EvPath_block_sum_e
-- name    : Cycbp.EvPath.block_sum_e
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:46:31.583833+00:00
-- url     : https://prove2.me/theorems/1fb65c35-a9a1-570b-a06b-66bc9a78fcc7
-- title:
--   Sums of $(k-1)^{i-2}$ elements of $S_2$ are edges of $P_n^i$
-- statement:
--   Let $k\ge 4$ and $n\ge 2(k-1)$ be natural numbers. Let $P_n$ be the path graph on the vertices $0,1,\dots,n-1$, with edges $\{j,j+1\}$, and let $P_n^i$ denote the graph obtained from $P_n$ after $i$ rounds of the $C_k$-bootstrap process (one round adds every non-edge $xy$, $x\ne y$, whose ends are joined by a path on exactly $k$ vertices of the current graph). Say that a natural number $e$ lies in $S_2$ (`Cycbp.S2 k e`) if $e\ge 1$ and there are natural numbers $s,p,q$ with $p+q+s=k-1$ and $e+q=s(k-1)+p$; equivalently $e=s(k-1)+t$ with $0\le s\le k-1$, $|t|\le k-1-s$ and $t\equiv k-1-s\pmod 2$.
--
--   Then for every $i\ge 2$, all $x,y\in\{0,\dots,n-1\}$ and every sequence $e_0,e_1,\dots$ of natural numbers such that $e_j\in S_2$ for all $j<(k-1)^{i-2}$ and
--
--   $$
--   x+\sum_{j=0}^{(k-1)^{i-2}-1} e_j = y,
--   $$
--
--   the pair $xy$ is an edge of $P_n^i$. No parity assumption on $k$ is made.
--
--   This is a building block for the even-$k$ analysis of the process on a path: it feeds the result that $xy\in E(P_n^i)$ whenever $(k-1)^i-(y-x)\in\Sigma_k$, which in the Lean proof plays the role of Proposition 6.6 of Fabian, Morris and Szabó for even $k$ and is used for the bipartite far case of the even upper bound $M_{C_k}(n)\le\lceil\log_{k-1}(2n+k^2-5k)\rceil$ (Theorem 1.2). The lemma says that a jump in round $i$ can be split into $(k-1)^{i-2}$ round-two jumps.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound

namespace Cycbp

open SimpleGraph

namespace EvPath

theorem block_sum_e {k n : ℕ} (hk : 4 ≤ k) (hn : 2 * (k - 1) ≤ n) :
    ∀ i, 2 ≤ i → ∀ (x y : Fin n) (e : ℕ → ℕ), (∀ j, j < (k - 1) ^ (i - 2) → S2 k (e j)) →
      x.val + ∑ j ∈ Finset.range ((k - 1) ^ (i - 2)), e j = y.val → (PP k n i).Adj x y := by sorry

end EvPath

end Cycbp

-- Prove2me | Theorems.hex_2b.hex_db.Thm_Cycbp_IsPathFn_append_closedOdd
-- name    : Cycbp.IsPathFn.append_closedOdd
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:43:55.575916+00:00
-- url     : https://prove2.me/theorems/2bdb754f-6ee3-546e-a7cb-9bff293f4a84
-- title:
--   Extending a simple path by a new neighbouring vertex
-- statement:
--   Let $V$ be any type of vertices and $G$ a simple graph on $V$. A path function (`IsPathFn G m f x y`) is a map $f:\mathbb N\to V$ such that $m\ge 1$, $f(0)=x$, $f(m-1)=y$, $f(0),\dots,f(m-1)$ are pairwise distinct and $f(t)f(t+1)$ is an edge of $G$ for every $t+1<m$; that is, a simple path on $m$ vertices (of length $m-1$) from $x$ to $y$.
--
--   Let $g$ be a path function of $G$ on $n$ vertices from $u$ to $v$, let $w$ be a neighbour of $v$ in $G$, and assume $w\ne g(i)$ for all $i<n$. Then the map
--   $$
--   i\ \longmapsto\ \begin{cases} g(i), & i<n,\\ w, & i\ge n,\end{cases}
--   $$
--   is a path function of $G$ on $n+1$ vertices from $u$ to $w$.
--
--   This is a support lemma in the Lean proof of Theorem 1.2 of the paper, used in building the paths that show the edge $v_\ell w_\ell$ appears in the final graph of the process (lower bound, even $k$).
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp

universe u

theorem IsPathFn.append_closedOdd {V : Type u} {G : SimpleGraph V} {n : ℕ} {g : ℕ → V} {u v w : V}
    (hg : IsPathFn G n g u v) (hvw : G.Adj v w) (hnew : ∀ i, i < n → g i ≠ w) :
    IsPathFn G (n + 1) (fun i => if i < n then g i else w) u w := by sorry

end Cycbp

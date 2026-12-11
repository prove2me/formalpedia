-- Prove2me | Theorems.hex_02.hex_79.Thm_Cycbp_k6_dist3
-- name    : Cycbp.k6_dist3
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:09:14.79879+00:00
-- url     : https://prove2.me/theorems/02793d2b-ced3-505c-aaa4-04cce17a8d4c
-- title:
--   Trees at $k = 6$: pairs at distance 3
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $k = 6$ and let $T$ be a finite tree with at least 7 vertices that contains a path on 6 vertices. If $x$ and $y$ are the two ends of a path of $T$ on 4 vertices (so they are at distance 3), then $xy$ is an edge of $T_3$.
-- source:
--   No published source: this is a new result. Statement 9 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case of even k for large n).

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem k6_dist3 [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (hcard : 7 ≤ Fintype.card V)
    {R : ℕ → V} {a b : V} (hR : IsPathFn T 6 R a b) {g : ℕ → V} {x y : V}
    (hg : IsPathFn T 4 g x y) : (proc 6 T 3).Adj (g 0) (g 3) := by sorry

end Cycbp

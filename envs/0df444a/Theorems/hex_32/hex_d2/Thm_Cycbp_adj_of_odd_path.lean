-- Prove2me | Theorems.hex_32.hex_d2.Thm_Cycbp_adj_of_odd_path
-- name    : Cycbp.adj_of_odd_path
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:09:07.058509+00:00
-- url     : https://prove2.me/theorems/32d2ff03-1b2c-5d15-bc84-5ec25d5ca792
-- title:
--   Hops along a path
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $k \ge 4$ be even, $b = k - 1$, and $r \ge 2$. Let $u_0 u_1 \cdots u_d$ be a path of a graph $G$ (with $d + 1$ distinct vertices) such that $d$ is odd and $b \le d \le b^{\,r-2} \cdot \tfrac{b^2 + 4b - 3}{2}$. Then $u_0 u_d$ is an edge of $G_r$.
-- source:
--   No published source: this is a new result. Statement 8 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case of even k for large n).

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem adj_of_odd_path {k : ℕ} (hk : 4 ≤ k) (heven : Even k) {G : SimpleGraph V} {u : ℕ → V}
    {x y : V} {d r : ℕ} (hu : IsPathFn G (d + 1) u x y) (hodd : d % 2 = 1) (hd : k - 1 ≤ d)
    (hr : 2 ≤ r) (hD : d ≤ (k - 1) ^ (r - 2) * (((k - 1) ^ 2 + 4 * (k - 1) - 3) / 2)) :
    (proc k G r).Adj x y := by sorry

end Cycbp

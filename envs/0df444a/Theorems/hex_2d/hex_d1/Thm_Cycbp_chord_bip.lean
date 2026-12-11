-- Prove2me | Theorems.hex_2d.hex_d1.Thm_Cycbp_chord_bip
-- name    : Cycbp.chord_bip
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:08:15.592354+00:00
-- url     : https://prove2.me/theorems/2dd1e7bd-d3a0-5d65-bfb8-2be2f9bb5b5c
-- title:
--   Chord theorem for even $k$: $j$ odd
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $k \ge 6$ be even and $j$ odd with $3 \le j \le k/2$. Let $J(k,j)$ be the cycle $c_0 c_1 \cdots c_{k-1} c_0$ together with the chord $c_0 c_j$. Then every pair $c_x c_y$ with $0 \le x, y \le k-1$ and $x + y$ odd is an edge of the graph after $\lfloor (k-j)/2 \rfloor + 1$ rounds of the $C_k$-process on $J(k,j)$. (So that graph contains the complete bipartite graph between the vertices of even and of odd index; the statement does not say that it has no further edge.)
-- source:
--   No published source: this is a new result. Statement 2 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case of even k for large n).

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase

namespace Cycbp

open SimpleGraph

variable {k : ℕ}

theorem chord_bip (hk6 : 6 ≤ k) (hke : k % 2 = 0) {j : ℕ} (hj3 : 3 ≤ j) (hjo : j % 2 = 1)
    (hjh : 2 * j ≤ k) (u v : Fin k) (huv : (u.val + v.val) % 2 = 1) :
    (JJ k j ((k - j) / 2 + 1)).Adj u v := by sorry

end Cycbp

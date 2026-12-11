-- Prove2me | Theorems.hex_30.hex_ce.Thm_Cycbp_chord_theorem_even
-- name    : Cycbp.chord_theorem_even
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:08:07.482963+00:00
-- url     : https://prove2.me/theorems/30ceddd5-bf06-59f4-bf09-b0f109365bff
-- title:
--   Chord theorem for even $k$: $j$ even
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $k \ge 6$ be even and $j$ even with $2 \le j \le k/2$. Let $J(k,j)$ be the cycle $c_0 c_1 \cdots c_{k-1} c_0$ together with the chord $c_0 c_j$. Then the graph after $(k-j)/2 + 1$ rounds of the $C_k$-process on $J(k,j)$ is the complete graph $K_k$.
-- source:
--   No published source: this is a new result. Statement 1 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case of even k for large n).

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase

namespace Cycbp

open SimpleGraph

variable {k : ℕ}

theorem chord_theorem_even (hk6 : 6 ≤ k) (hke : k % 2 = 0) {j : ℕ} (hj2 : 2 ≤ j) (hje : j % 2 = 0)
    (hjh : 2 * j ≤ k) : JJ k j ((k - j) / 2 + 1) = ⊤ := by sorry

end Cycbp

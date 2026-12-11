-- Prove2me | Theorems.hex_02.hex_58.Thm_Cycbp_k41_four
-- name    : Cycbp.k41_four
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:17:25.307431+00:00
-- url     : https://prove2.me/theorems/0258270b-4e7b-5700-8321-3c3b3379de74
-- title:
--   Two paths joined by an edge: the statements S(i) and T(i)
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_4$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $4$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_4}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. A *two-path structure* in $G$ consists of two paths $v_0 \cdots v_l$ and $w_0 \cdots w_{l'}$ ($l, l' \ge 0$) with $v_0 w_0$ an edge and $v_j \ne w_{j'}$ whenever $j \ne j'$; its walk $v_l \cdots v_0 w_0 \cdots w_{l'}$ has $L = l + l' + 1$ edges and ends $x = v_l$, $y = w_{l'}$. (In Lean: a fold walk `FoldWalk G u L c` with $c < L$, where $u_0, \dots, u_L$ is the walk, $l = c$ and $l' = L - 1 - c$.) For every graph $G$, every $i \ge 0$ and every two-path structure in $G$: **S(i)** if $L$ is odd, $x \ne y$ and $L \le 3^i - 2$, then $xy$ is an edge of $G_i$; **T(i)** if $|l - l'| = 2$ and $L \le 3^i$, then $xy$ is an edge of $G_i$.
-- source:
--   No published source: this is a new result. Statement 3 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case k = 4 for large n).

import Definitions.hex_9f.hex_62.Def_FMS1_Even_Upper_NonBip_Fold

namespace Cycbp

open SimpleGraph

universe u

theorem k41_four {V : Type u} (G : SimpleGraph V) (i : ℕ) :
    (∀ (u : ℕ → V) (L c : ℕ), FoldWalk G u L c → c < L → Odd L → u 0 ≠ u L → L + 2 ≤ 3 ^ i →
      (proc 4 G i).Adj (u 0) (u L)) ∧
    (∀ (u : ℕ → V) (L c : ℕ), FoldWalk G u L c → c < L →
      (L - 1 - c + 2 = c ∨ c + 2 = L - 1 - c) → L ≤ 3 ^ i → (proc 4 G i).Adj (u 0) (u L)) := by sorry

end Cycbp

-- Prove2me | Theorems.hex_34.hex_31.Thm_Cycbp_exists_foldWalk_of_odd_walk
-- name    : Cycbp.exists_foldWalk_of_odd_walk
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:17:35.961373+00:00
-- url     : https://prove2.me/theorems/34318b8f-9c0a-57ba-ac25-fbeb03326eed
-- title:
--   Odd walks give short two-path structures
-- statement:
--   A *two-path structure* in $G$ consists of two paths $v_0 \cdots v_l$ and $w_0 \cdots w_{l'}$ ($l, l' \ge 0$) with $v_0 w_0$ an edge and $v_j \ne w_{j'}$ whenever $j \ne j'$; its walk $v_l \cdots v_0 w_0 \cdots w_{l'}$ has $L = l + l' + 1$ edges and ends $x = v_l$, $y = w_{l'}$. (In Lean: a fold walk `FoldWalk G u L c` with $c < L$, where $u_0, \dots, u_L$ is the walk, $l = c$ and $l' = L - 1 - c$.) Let $G$ be a graph on $m$ vertices (finite) and $x \ne y$ two vertices joined by a walk with an odd number of edges. Then $G$ contains a two-path structure with ends $x$ and $y$ in which $L$ is odd and either $L = 1$ or $L \le 2m - 5$.
-- source:
--   No published source: this is a new result. Statement 4 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case k = 4 for large n).

import Definitions.hex_9f.hex_62.Def_FMS1_Even_Upper_NonBip_Fold

namespace Cycbp

open SimpleGraph

universe u

theorem exists_foldWalk_of_odd_walk {V : Type u} [Fintype V] (G : SimpleGraph V) (x y : V)
    (hxy : x ≠ y) (w : G.Walk x y) (hw : Odd w.length) :
    ∃ (u : ℕ → V) (L c : ℕ), FoldWalk G u L c ∧ c < L ∧ Odd L ∧
      (L = 1 ∨ L + 5 ≤ 2 * Fintype.card V) ∧ u 0 = x ∧ u L = y := by sorry

end Cycbp

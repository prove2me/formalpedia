-- Prove2me | Theorems.hex_08.hex_87.Thm_Cycbp_lol_path_end
-- name    : Cycbp.lol_path_end
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:36:06.166383+00:00
-- url     : https://prove2.me/theorems/0887866a-6fe2-5c67-8f78-64bee1215373
-- title:
--   In the lollipop $L_k$, every Hamiltonian path joins vertex $k-1$ to vertex $0$ or $1$
-- statement:
--   Let $k\ge 5$ and let $L_k$ (the *lollipop*) be the graph on vertex set $\{0,1,\dots,k-1\}$ whose edges are $\{i,i+1\}$ for $0\le i\le k-2$ together with the chord $\{0,2\}$. If $L_k$ contains a path on $k$ vertices (distinct vertices, consecutive ones adjacent) from $x$ to $y$, then
--
--   $$\big(x=k-1\ \text{and}\ y\le1\big)\quad\text{or}\quad\big(y=k-1\ \text{and}\ x\le1\big).$$
--
--   It is part of the Lean analysis of the lollipop $L_k$, which shows that for odd $k\ge5$ the $C_k$-process on $L_k$ fills in the complete graph but needs at least $(k+1)/2$ rounds; this gives the lower bound $M_{C_k}(n)\ge (k+1)/2$ for $n\ge k$ in the proof of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem lol_path_end {k : ℕ} (hk : 5 ≤ k) {f : ℕ → Fin k} {x y : Fin k}
    (hf : IsPathFn (lollipop k) k f x y) :
    (x.val = k - 1 ∧ y.val ≤ 1) ∨ (y.val = k - 1 ∧ x.val ≤ 1) := by sorry

end Cycbp

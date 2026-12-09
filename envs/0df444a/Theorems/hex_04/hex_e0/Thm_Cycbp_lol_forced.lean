-- Prove2me | Theorems.hex_04.hex_e0.Thm_Cycbp_lol_forced
-- name    : Cycbp.lol_forced
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:35:55.377848+00:00
-- url     : https://prove2.me/theorems/04e08ee6-89ed-5633-893a-6ecb50eaede2
-- title:
--   In the lollipop $L_k$, a Hamiltonian path starting at the tail end is forced along the tail
-- statement:
--   Let $k\ge 5$ and let $L_k$ (the *lollipop*) be the graph on vertex set $\{0,1,\dots,k-1\}$ whose edges are $\{i,i+1\}$ for $0\le i\le k-2$ together with the chord $\{0,2\}$. Let $f_0,\dots,f_{k-1}$ be a path on $k$ vertices in $L_k$ (distinct vertices, consecutive ones adjacent) from $z=f_0$ to $y=f_{k-1}$, and suppose $z=k-1$. Then
--
--   $$f_t=k-1-t\qquad\text{for every } t \text{ with } t+3\le k.$$
--
--   It is part of the Lean analysis of the lollipop $L_k$, which shows that for odd $k\ge5$ the $C_k$-process on $L_k$ fills in the complete graph but needs at least $(k+1)/2$ rounds; this gives the lower bound $M_{C_k}(n)\ge (k+1)/2$ for $n\ge k$ in the proof of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem lol_forced {k : ℕ} (hk : 5 ≤ k) {f : ℕ → Fin k} {z y : Fin k}
    (hf : IsPathFn (lollipop k) k f z y) (hz : z.val = k - 1) :
    ∀ t, t + 3 ≤ k → (f t).val = k - 1 - t := by sorry

end Cycbp

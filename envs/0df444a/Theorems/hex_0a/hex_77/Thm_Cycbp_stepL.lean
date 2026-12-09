-- Prove2me | Theorems.hex_0a.hex_77.Thm_Cycbp_stepL
-- name    : Cycbp.stepL
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:59:14.62232+00:00
-- url     : https://prove2.me/theorems/0a77e24d-1805-5a52-beed-2a5497a7b741
-- title:
--   Step L: $\mathrm{Last}(i)$ in $J_r$ with $j+2i+2=k$ makes $J_{r+1}$ complete
-- statement:
--   Let $k$ and $j$ be natural numbers. The graph $J(k,j)$ has vertex set $\{0,1,\dots,k-1\}$; its edges are the cycle edges $\{u,v\}$ with $u\ne v$ and $v-u\equiv\pm1\pmod k$, together with the chord $\{0,j\}$. For an integer $x$ write $c_x$ for the vertex $x \bmod k$ (so $c_x=c_{x+k}$). One round of the $C_k$-bootstrap process turns a graph $G$ into the graph whose edges are those of $G$ together with every pair $uv$, $u\ne v$, that is joined in $G$ by a path on exactly $k$ vertices (adding $uv$ completes a copy of $C_k$). Write $J_i$ (`Cycbp.JJ k j i`) for the graph obtained from $J(k,j)$ after $i$ rounds, with $J_0=J(k,j)$.
--
--   For a natural number $i$ let $I_i=\{x\in\mathbb Z:\ -i\le x\le j+i\}$ (an arc of the cycle around the chord, in integer coordinates). For natural numbers $i,r$, the property $\mathrm{Last}(i)$ in $J_r$ (`Cycbp.HoldsLast k j i r`) asserts that $c_xc_y$ is an edge of $J_r$ in each of the following cases: (a) $x,y\in I_i$, $x+y$ odd, and $\{x,y\}\ne\{-i,\,j+i\}$; (b) $x=j+i+1$ and $y\in I_i$; (c) $y=j+i+1$ and $x\in I_i$.
--
--   Let $k\ge5$, let $j$ be odd, and let $i,r$ be natural numbers with $j+2i+2=k$. If $\mathrm{Last}(i)$ holds in $J_r$, then $J_{r+1}$ is the complete graph on $\{0,\dots,k-1\}$:
--   $$J_{r+1}=K_k.$$
--
--   This is the final round of the odd-$j$ case (it is applied with $r=i+1$). It is part of the Lean proof of the *chord theorem*: for odd $k\ge5$ and $2\le j\le (k-1)/2$, the graph $J_{(k-1)/2-\lfloor j/2\rfloor+1}$ is complete, i.e. the $C_k$-process started from a $k$-cycle with one chord fills in completely within that many rounds. The chord theorem is a support result in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó on the maximum running time of the $C_k$-bootstrap process.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_f1.hex_36.Def_Cycbp_ChordA

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

theorem stepL (hk5 : 5 ≤ k) {j i r : ℕ} (hjo : j % 2 = 1) (hY : j + 2 * i + 2 = k)
    (H : HoldsLast k j i r (by omega)) : JJ k j (r + 1) = ⊤ := by sorry

end Cycbp

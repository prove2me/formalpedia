-- Prove2me | Theorems.hex_2b.hex_48.Thm_Cycbp_stepF
-- name    : Cycbp.stepF
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:57:56.148076+00:00
-- url     : https://prove2.me/theorems/2b48a47f-3a4c-5a76-96ce-dc0da857fcb2
-- title:
--   Step F: $\mathrm{Cl}(i)$ with $j+2i+1=k$ makes $J_{i+1}$ complete
-- statement:
--   Let $k$ and $j$ be natural numbers. The graph $J(k,j)$ has vertex set $\{0,1,\dots,k-1\}$; its edges are the cycle edges $\{u,v\}$ with $u\ne v$ and $v-u\equiv\pm1\pmod k$, together with the chord $\{0,j\}$. For an integer $x$ write $c_x$ for the vertex $x \bmod k$ (so $c_x=c_{x+k}$). One round of the $C_k$-bootstrap process turns a graph $G$ into the graph whose edges are those of $G$ together with every pair $uv$, $u\ne v$, that is joined in $G$ by a path on exactly $k$ vertices (adding $uv$ completes a copy of $C_k$). Write $J_i$ (`Cycbp.JJ k j i`) for the graph obtained from $J(k,j)$ after $i$ rounds, with $J_0=J(k,j)$.
--
--   For a natural number $i$ let $I_i=\{x\in\mathbb Z:\ -i\le x\le j+i\}$ (an arc of the cycle around the chord, in integer coordinates). The near-clique invariant $\mathrm{Cl}(i)$ (`Cycbp.HoldsCl k j i`) asserts that $c_xc_y$ is an edge of $J_i$ for all integers $x\ne y$ in $I_i$, except when one of $x,y$ lies in $\{-i,\,-i+1\}$ and the other lies in $\{j+i-1,\,j+i\}$ (four excluded pairs).
--
--   Let $k\ge5$, let $2\le j<k$, and let $i$ be a natural number with $j+2i+1=k$ (so the arc $I_i$ covers all $k$ vertices). If $\mathrm{Cl}(i)$ holds in $J_i$, then $J_{i+1}$ is the complete graph:
--   $$J_{i+1}=K_k.$$
--
--   This is the final round of the chain of $\mathrm{Cl}$ invariants. It is part of the Lean proof of the *chord theorem*: for odd $k\ge5$ and $2\le j\le (k-1)/2$, the graph $J_{(k-1)/2-\lfloor j/2\rfloor+1}$ is complete, i.e. the $C_k$-process started from a $k$-cycle with one chord fills in completely within that many rounds. The chord theorem is a support result in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó on the maximum running time of the $C_k$-bootstrap process.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_a9.hex_aa.Def_Cycbp_ChordE

namespace Cycbp

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

open SimpleGraph

variable {k : ℕ}

theorem stepF (hk5 : 5 ≤ k) {j i : ℕ} (hj2 : 2 ≤ j) (hjk : j < k) (hN : j + 2 * i + 1 = k)
    (H : HoldsCl k j i (by omega)) : JJ k j (i + 1) = ⊤ := by sorry

end Cycbp

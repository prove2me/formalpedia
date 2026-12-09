-- Prove2me | Theorems.hex_40.hex_38.Thm_Cycbp_mv_bridge_down
-- name    : Cycbp.mv_bridge_down
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:04:10.466751+00:00
-- url     : https://prove2.me/theorems/40389310-a226-5252-bf1f-25e3ee56d7c3
-- title:
--   Bridge move: off-cycle vertices attached to $c_a$ and $c_{a+3}$ become adjacent after one round
-- statement:
--   Let $k\ge 1$ and let $c_0,\dots,c_{k-1}$ be distinct vertices of a vertex set $V$; indices are read modulo $k$, i.e. $c_j:=c_{j \bmod k}$ for every integer $j$. Let $G$ be a graph on $V$ containing the $k$-cycle $C=c_0c_1\cdots c_{k-1}c_0$, that is, $c_jc_{j+1}$ is an edge of $G$ for every $j\in\mathbb Z$. A vertex is *off the cycle* if it is none of the $c_i$. Let $k\ge5$, let $u\neq v$ be two vertices off the cycle, and let $a\in\mathbb Z$ be such that $uc_a$ and $vc_{a+3}$ are edges of $G$. Then
--
--   $$uv\in E(G_1).$$
--
--   Here $G_1$ denotes the graph after one round of the $C_k$-bootstrap process: $xy$ is an edge of $G_1$ if it is an edge of $G$, or if $x\neq y$ and $G$ contains a path on exactly $k$ vertices from $x$ to $y$ (so that adding $xy$ closes a copy of $C_k$).
--
--   This is one of the four elementary 'moves' (two-step, bridge, landing, chord) that the paper uses, in its section on close pairs, to prove the theorem 'a cycle with a vertex attached'; that theorem in turn yields the 'close pairs' theorem in the Lean proof of Theorem 1.2 for odd $k$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

section Cyc

variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c)

variable {G : SimpleGraph V} (hcyc : CycOf hk c G)
include hc hcyc

theorem mv_bridge_down (hk5 : 5 ≤ k) {u v : V} (hu : Off c u) (hv : Off c v) (huv : u ≠ v) {a : ℤ}
    (ha : G.Adj u (cyc hk c a)) (hb : G.Adj v (cyc hk c (a + 3))) : (step k G).Adj u v := by sorry

end Cyc

end Cycbp

-- Prove2me | Theorems.hex_04.hex_2f.Thm_Cycbp_mv_land_minus
-- name    : Cycbp.mv_land_minus
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:04:28.141208+00:00
-- url     : https://prove2.me/theorems/042fcc5a-9184-52d6-9652-0f5ead25d5fe
-- title:
--   Landing move: a path of length $\ell$ from $u$ to $c_s$ yields $uc_{s-\ell-1}$ after one round
-- statement:
--   Let $k\ge 1$ and let $c_0,\dots,c_{k-1}$ be distinct vertices of a vertex set $V$; indices are read modulo $k$, i.e. $c_j:=c_{j \bmod k}$ for every integer $j$. Let $G$ be a graph on $V$ containing the $k$-cycle $C=c_0c_1\cdots c_{k-1}c_0$, that is, $c_jc_{j+1}$ is an edge of $G$ for every $j\in\mathbb Z$. A vertex is *off the cycle* if it is none of the $c_i$. Let $\ell$ be a natural number with $1\le\ell$ and $\ell+2\le k$, let $s\in\mathbb Z$, and let $u$ be a vertex. Assume $G$ contains a path $u=a_0,a_1,\dots,a_\ell=c_s$ on $\ell+1$ vertices from $u$ to $c_s$ such that $a_0,\dots,a_{\ell-1}$ are all off the cycle (a path on $\ell+1$ vertices: distinct vertices, consecutive ones adjacent). Then
--
--   $$uc_{s-\ell-1}\in E(G_1).$$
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

theorem mv_land_minus {u : V} {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ + 2 ≤ k) {s : ℤ} {a : ℕ → V}
    (ha : IsPathFn G (ℓ + 1) a u (cyc hk c s)) (hoff : ∀ t, t < ℓ → Off c (a t)) :
    (step k G).Adj u (cyc hk c (s - ℓ - 1)) := by sorry

end Cyc

end Cycbp

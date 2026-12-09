-- Prove2me | Theorems.hex_29.hex_d8.Thm_Cycbp_walk_between
-- name    : Cycbp.walk_between
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:28:44.369948+00:00
-- url     : https://prove2.me/theorems/29d84546-9cc1-5e20-8f91-51a5b0c1e4e9
-- title:
--   A walk between two vertices of a path that stays on the path
-- statement:
--   Let $G$ be a simple graph on a vertex type $V$, let $n$ be a natural number, $a, b \in V$, and let $f$ be a path function of $G$ on $n$ vertices from $a$ to $b$; here a *path function* (`Cycbp.IsPathFn`) of $G$ on $n$ vertices from $x$ to $y$ is a map $f:\mathbb N\to V$ with $n \ge 1$, $f(0) = x$, $f(n-1) = y$, $f(t)$ adjacent to $f(t+1)$ in $G$ for all $t + 1 < n$, and $f(0),\dots,f(n-1)$ pairwise distinct; in other words, $f(0), f(1), \dots, f(n-1)$ lists the vertices of a simple path from $x$ to $y$.
--
--   For all indices $i, j < n$ there is a walk in $G$ from $f(i)$ to $f(j)$ (in either direction along the path) every vertex $z$ of which satisfies
--
--   $$
--   z = f(t) \quad\text{for some } t < n .
--   $$
--
--   This is part of the walk infrastructure for the extraction lemma in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

theorem walk_between {n : ℕ} {f : ℕ → V} {a b : V} (hf : IsPathFn G n f a b) {i j : ℕ}
    (hi : i < n) (hj : j < n) : ∃ w : G.Walk (f i) (f j), ∀ z ∈ w.support, ∃ t, t < n ∧ f t = z := by sorry

variable [DecidableEq V]

end Cycbp

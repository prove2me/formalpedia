-- Prove2me | Theorems.hex_2f.hex_3f.Thm_Cycbp_exists_walk_fn
-- name    : Cycbp.exists_walk_fn
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:28:20.306494+00:00
-- url     : https://prove2.me/theorems/2f3f4b58-f3df-5144-99b5-182304b8e3c9
-- title:
--   A sequence of consecutive adjacent vertices gives a walk
-- statement:
--   Let $G$ be a simple graph on a vertex type $V$ and let $f : \mathbb N \to V$ be any map. For all natural numbers $n$ and $i$: if $f(i+t)$ is adjacent to $f(i+t+1)$ in $G$ for every $t < n$, then there is a walk in $G$ from $f(i)$ to $f(i+n)$ whose sequence of vertices is exactly
--
--   $$
--   f(i),\ f(i+1),\ \dots,\ f(i+n).
--   $$
--
--   This is a basic piece of infrastructure for handling paths given as functions $\mathbb N \to V$ (path functions), which keeps index arithmetic in the natural numbers. It is a support lemma in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

theorem exists_walk_fn (f : ℕ → V) : ∀ (n i : ℕ),
    (∀ t, t < n → G.Adj (f (i + t)) (f (i + t + 1))) →
      ∃ p : G.Walk (f i) (f (i + n)), p.support = (List.range (n + 1)).map (fun t => f (i + t)) := by sorry

end Cycbp

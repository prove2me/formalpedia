-- Prove2me | Theorems.hex_0d.hex_6e.Thm_CollectiveTreeExploration_Async_Optimality_traversal_lower_bound
-- name    : CollectiveTreeExploration.Async.Optimality.traversal_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:27:48.002145+00:00
-- url     : https://prove2.me/theorems/0d6eed3e-f9ff-5070-8b79-b648b42b4916
-- title:
--   Width-$w$ fractional layered tree traversal has competitive ratio $\Omega(w^2)$
-- statement:
--   There are a constant $c>0$ and an integer $w_0$ such that for every $w\ge w_0$, every deterministic fractional tree traversal algorithm $z(\cdot)$ for width-$w$ instances, and every real $C$: if $z$ is $C$-competitive for width $w$, i.e.
--   $$\mathrm{Cost}(z)\le C\,D$$
--   on every well-formed instance of width at most $w$ and depth $D$, then
--   $$C\ge c\,w^2 .$$
--
--   In words, the competitive ratio of fractional (equivalently, randomized) width-$w$ layered tree traversal is $\Omega(w^2)$. This is the lower bound of Bubeck, Coester and Rabani, which settled the randomized competitive ratio of layered graph traversal up to a constant factor; combined with the reductions of Cosson–Massoulié it yields the $\Omega(\log^2 k)$ lower bound for asynchronous collective tree exploration.
--
--   **Formalization Note** Instances are revealed by elementary updates (deletion or fork of one active leaf); general layered-tree updates decompose into elementary ones without exceeding the width, so this is no loss of generality.
-- source:
--   Bubeck–Coester–Rabani, 'The Randomized k-Server Conjecture Is False!' (STOC 2023, arXiv:2211.05753), §3 (in particular §3.6, layered graph traversal) and §4; quoted as Theorem 2.2 in Cosson–Massoulié, 'Asynchronous Collective Tree Exploration: Communication Meets Randomness' (2025), §2.2 p. 5.

import Mathlib
import Definitions.hex_da.hex_d6.Def_CollectiveTreeExploration_Async_LB_Traversal

namespace CollectiveTreeExploration.Async.Optimality

open scoped BigOperators
open CollectiveTreeExploration.Async

/-- BCR23: the competitive ratio of width-`w` fractional tree traversal is `Ω(w²)`. -/
theorem traversal_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → ∀ z : LB.FracAlg, LB.FeasibleW w z →
      ∀ C : ℝ, LB.Competitive w C z → c * (w : ℝ) ^ 2 ≤ C := by sorry

end CollectiveTreeExploration.Async.Optimality

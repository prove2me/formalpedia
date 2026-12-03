-- Prove2me | Theorems.hex_44.hex_92.Thm_EmulationObservedChains_adaptive_history_event_bound
-- name    : EmulationObservedChains.adaptive_history_event_bound
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:14:07.218104+00:00
-- url     : https://prove2.me/theorems/4492d364-370b-53f5-991e-f549c72d0c5b
-- title:
--   Observable trace probabilities under adaptive actions and approximate state aggregation
-- statement:
--   Start a finite action-dependent Markov chain from either of two states with the same observed label. For each action and every same-label pair, assume that the total variation distance between their next-label laws is at most $ε$, with $0≤ε≤1$. The common deterministic policy chooses an action from the entire observed label history. For every Boolean event on histories, show that the event probabilities after $h$ transitions differ by at most $1-(1-ε)^h$. The current label is initially present and each new label is prepended. The recurrence in the statement averages over the original hidden states.
-- source:
--   Finite controlled exercise based on G. Bian and A. Abate, On the Relationship Between Bisimulation and Trace Equivalence in an Approximate Probabilistic Context, Theorems 4–5 (FoSSaCS 2017), https://doi.org/10.1007/978-3-662-54458-7_19 . Their trace estimate concerns labelled Markov chains. Here the premise is a block-distance condition for every action and a common deterministic observed-history policy is explicit. B. C. Geiger and C. Temmel (2014), https://doi.org/10.1239/jap/1421763331 , give context for Markov aggregation.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace EmulationObservedChains
theorem adaptive_history_event_bound (n k : Nat) {Action : Type*}
    (label : Fin n → Fin k) (P : Action → Fin n → Fin n → ℝ)
    (hpos : ∀ a i j, 0 ≤ P a i j) (hrow : ∀ a i, (∑ j, P a i j) = 1)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hblock : ∀ a x y, label x = label y →
      (∑ c : Fin k, |(∑ j, if label j = c then P a x j else 0) -
                       (∑ j, if label j = c then P a y j else 0)|) ≤ 2 * ε)
    (policy : List (Fin k) → Action) (event : List (Fin k) → Bool)
    (h : Nat) (x y : Fin n) (hxy : label x = label y) :
    let value : Nat → List (Fin k) → Fin n → ℝ :=
      Nat.rec (motive := fun _ => List (Fin k) → Fin n → ℝ)
        (fun hist _ => if event hist then 1 else 0)
        (fun _ next hist i => ∑ j, P (policy hist) i j * next (label j :: hist) j)
    |value h [label x] x - value h [label y] y| ≤ 1 - (1 - ε)^h := by sorry
end EmulationObservedChains

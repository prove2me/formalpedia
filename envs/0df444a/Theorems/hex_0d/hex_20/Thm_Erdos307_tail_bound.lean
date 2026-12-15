-- Prove2me | Theorems.hex_0d.hex_20.Thm_Erdos307_tail_bound
-- name    : Erdos307.tail_bound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:54:14.520717+00:00
-- url     : https://prove2.me/theorems/0d20db21-5dd5-53c3-9d7b-fff9423e77f4
-- title:
--   Tail bound
-- statement:
--   **Tail bound.** In a solution with `r ∈ Q` (primes, or pairwise coprime positive integers), `r * ∏ Q' = num P` where `Q' = Q.erase r`; in particular `r ≤ num P`.
--
--   _Role:_ part of the known reductions for Erdős Problem 307 (erdosproblems.com/307, open): finite sets of primes P, Q with (Σ_P 1/p)(Σ_Q 1/q) = 1. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem307/Erdos307/Sixty.lean#L54-L65

import Mathlib
import Definitions.hex_24.hex_2e.Def_E307_Basic

open Erdos307
open Finset

theorem Erdos307.tail_bound {P Q : Finset ℕ}
    (hP : (P : Set ℕ).Pairwise Nat.Coprime) (hQ : (Q : Set ℕ).Pairwise Nat.Coprime)
    (hP0 : ∀ p ∈ P, 0 < p) (hQ0 : ∀ q ∈ Q, 0 < q)
    (h : (∑ p ∈ P, (1 : ℚ) / p) * (∑ q ∈ Q, (1 : ℚ) / q) = 1) {r : ℕ} (hr : r ∈ Q) :
    r * ∏ t ∈ Q.erase r, t = num P ∧ r ≤ num P := by sorry

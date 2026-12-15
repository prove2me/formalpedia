-- Prove2me | Theorems.hex_2b.hex_db.Thm_Erdos307_num_insert_two
-- name    : Erdos307.num_insert_two
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:54:10.85583+00:00
-- url     : https://prove2.me/theorems/2bdb5482-cb15-559f-8b91-583c8be26066
-- title:
--   Adding one element r to R
-- statement:
--   Adding one element `r` to `R`: the two quantities of the square test.
--
--   _Role:_ part of the known reductions for Erdős Problem 307 (erdosproblems.com/307, open): finite sets of primes P, Q with (Σ_P 1/p)(Σ_Q 1/q) = 1. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem307/Erdos307/Sixty.lean#L22-L30

import Mathlib
import Definitions.hex_24.hex_2e.Def_E307_Basic

open Erdos307
open Finset

theorem Erdos307.num_insert_two {r : ℕ} {R : Finset ℕ} (hr : r ∉ R) :
    ((num (insert r R) : ℤ) + 2 * ∏ t ∈ insert r R, (t : ℤ) =
        r * ((num R : ℤ) + 2 * ∏ t ∈ R, (t : ℤ)) + ∏ t ∈ R, (t : ℤ)) ∧
    ((num (insert r R) : ℤ) - 2 * ∏ t ∈ insert r R, (t : ℤ) =
        r * ((num R : ℤ) - 2 * ∏ t ∈ R, (t : ℤ)) + ∏ t ∈ R, (t : ℤ)) := by sorry

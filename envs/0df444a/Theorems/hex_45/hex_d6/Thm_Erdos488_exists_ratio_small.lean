-- Prove2me | Theorems.hex_45.hex_d6.Thm_Erdos488_exists_ratio_small
-- name    : Erdos488.exists_ratio_small
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:38:39.086683+00:00
-- url     : https://prove2.me/theorems/45d67638-b1ae-5b1c-ab50-f2fb50c1e915
-- title:
--   Along powers of 67, Ψ cannot grow by a factor 1.01 at every step from some point on
-- statement:
--   Along powers of 67, `Ψ` cannot grow by a factor `1.01` at every step from some point on: it would grow exponentially, while `Ψ (67^j)` is at most polynomial in `j`.
--
--   _Role:_ part of a proof that Erdős Problem 488 (erdosproblems.com/488) has a negative answer, via a counterexample built from 61-smooth numbers; `Statement` is the formal-conjectures statement `erdos_488`. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem488/Erdos488/Smooth.lean#L113-L148

import Mathlib
import Definitions.hex_06.hex_4f.Def_E488_Smooth

open Finset Filter Topology
open scoped Classical
open Erdos488

theorem Erdos488.exists_ratio_small (j₀ : ℕ) :
    ∃ j ≥ j₀, (Psi (67 ^ (j + 1)) : ℝ) ≤ 1.01 * Psi (67 ^ j) := by sorry

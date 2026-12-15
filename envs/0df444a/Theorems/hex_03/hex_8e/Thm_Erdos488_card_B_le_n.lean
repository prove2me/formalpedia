-- Prove2me | Theorems.hex_03.hex_8e.Thm_Erdos488_card_B_le_n
-- name    : Erdos488.card_B_le_n
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:38:53.418174+00:00
-- url     : https://prove2.me/theorems/038ed96d-0985-586a-a31c-0964a2b6d5a9
-- title:
--   Step 1
-- statement:
--   **Step 1.** `|B ∩ [1, n]| = |A|`.
--
--   _Role:_ part of a proof that Erdős Problem 488 (erdosproblems.com/488) has a negative answer, via a counterexample built from 61-smooth numbers; `Statement` is the formal-conjectures statement `erdos_488`. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem488/Erdos488/Counting.lean#L159-L171

import Mathlib
import Definitions.hex_37.hex_7a.Def_E488_Counting

open Finset
open scoped Classical
open Erdos488
variable (T : ℕ)

theorem Erdos488.card_B_le_n (hT : 1 ≤ T) :
    #{k ∈ Icc 1 (67 * T - 1) | k ∈ Bset (Aset T)} = #(Aset T) := by sorry

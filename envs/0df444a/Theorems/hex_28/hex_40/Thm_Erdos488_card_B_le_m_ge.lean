-- Prove2me | Theorems.hex_28.hex_40.Thm_Erdos488_card_B_le_m_ge
-- name    : Erdos488.card_B_le_m_ge
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:39:01.835387+00:00
-- url     : https://prove2.me/theorems/2840714b-2720-57b6-9764-262660765b82
-- title:
--   Step 3 (lower bound)
-- statement:
--   **Step 3 (lower bound).** For every finite set `U` of smooth numbers above `T`, `|B ∩ [1, m]| ≥ m·W·Σ_{u ∈ U} 1/u`.
--
--   _Role:_ part of a proof that Erdős Problem 488 (erdosproblems.com/488) has a negative answer, via a counterexample built from 61-smooth numbers; `Statement` is the formal-conjectures statement `erdos_488`. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem488/Erdos488/Counting.lean#L182-L223

import Mathlib
import Definitions.hex_37.hex_7a.Def_E488_Counting

open Finset
open scoped Classical
open Erdos488
variable (T : ℕ)

theorem Erdos488.card_B_le_m_ge (hT : 1 ≤ T) {U : Finset ℕ} (hU : ∀ u ∈ U, u ∈ S ∧ T < u) :
    (mval T U : ℝ) * W * ∑ u ∈ U, (1 / (u : ℝ)) ≤
      #{k ∈ Icc 1 (mval T U) | k ∈ Bset (Aset T)} := by sorry

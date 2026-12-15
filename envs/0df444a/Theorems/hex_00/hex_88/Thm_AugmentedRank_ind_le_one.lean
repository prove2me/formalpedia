-- Prove2me | Theorems.hex_00.hex_88.Thm_AugmentedRank_ind_le_one
-- name    : AugmentedRank.ind_le_one
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:24:05.214709+00:00
-- url     : https://prove2.me/theorems/0088426d-4c09-522e-8fc3-cb746f4b081b
-- title:
--   Indicator vectors are 0/1
-- statement:
--   For a finite set `e ⊆ {0, …, n−1}` and an index `i`, the indicator `ind e i` is at most 1.
--
--   _Role:_ a basic lemma in the formalisation of Nasernejad and Toledo's augmented-rank criterion (arXiv:2612.01060). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/AugmentedRank/AugmentedRank/Basic.lean#L25-L26

import Mathlib
import Definitions.hex_e6.hex_43.Def_AR_Basic

open Finset
open AugmentedRank
variable {n : ℕ}

theorem AugmentedRank.ind_le_one (e : Finset (Fin n)) (i : Fin n) : ind e i ≤ 1 := by sorry

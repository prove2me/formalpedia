-- Prove2me | Theorems.hex_40.hex_d6.Thm_Erdos881_IsAsymptoticAddBasisOfOrder_mono
-- name    : Erdos881.IsAsymptoticAddBasisOfOrder.mono
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:30:19.721256+00:00
-- url     : https://prove2.me/theorems/40d6ee7d-d57b-567c-8341-4c2a56ba86f4
-- title:
--   Supersets of an asymptotic basis are asymptotic bases
-- statement:
--   If `A ⊆ A'` and `A` is an asymptotic additive basis of order `k` (every sufficiently large integer is a sum of `k` elements of `A`), then so is `A'`.
--
--   _Role:_ a basic lemma for Erdős Problem 881 (erdosproblems.com/881). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem881/Erdos881/Basic.lean#L57-L59

import Mathlib
import Definitions.hex_0a.hex_d2.Def_E881_Basic

open Filter
open Erdos881

theorem Erdos881.IsAsymptoticAddBasisOfOrder.mono {A A' : Set ℕ} {k : ℕ} (h : A ⊆ A')
    (hA : IsAsymptoticAddBasisOfOrder A k) : IsAsymptoticAddBasisOfOrder A' k := by sorry

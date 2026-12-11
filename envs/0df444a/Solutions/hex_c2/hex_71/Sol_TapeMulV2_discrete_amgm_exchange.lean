-- Prove2me | solution 1 for TapeMulV2.discrete_amgm_exchange
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:38.297221+00:00
-- url     : https://prove2.me/submissions/41e2a23a-15c6-4e76-b6f9-0a46ce263095

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Mathlib.Tactic

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat


theorem solution (a b : Nat) (h : a + 2 ≤ b) :
    a * b < (a + 1) * (b - 1) := by 
  obtain ⟨c, rfl⟩ : ∃ c, b = a + 2 + c := ⟨b - (a+2), by omega⟩
  rw [show a + 2 + c - 1 = a + 1 + c by omega]; nlinarith

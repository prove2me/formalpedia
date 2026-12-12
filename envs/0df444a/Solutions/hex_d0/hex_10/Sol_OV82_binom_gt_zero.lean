-- Prove2me | solution 1 for OV82.binom_gt_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:37:24.064918+00:00
-- url     : https://prove2.me/submissions/5c093a72-7f14-4449-b3e0-2c4d1847fb0a

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [binom]
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [binom]
    rw [ih k (by omega), ih (k+1) (by omega)]

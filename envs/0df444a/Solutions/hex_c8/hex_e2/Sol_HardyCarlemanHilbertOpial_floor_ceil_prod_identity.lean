-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.floor_ceil_prod_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:46:18.233057+00:00
-- url     : https://prove2.me/submissions/58bffb81-3514-4290-99cc-7e0c020aebd0

import Mathlib
import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (N : Nat) :
    4 * ((N / 2 : Nat) : Int) * (((N + 1) / 2 : Nat) : Int)
      = if (N : Int) % 2 = 0 then (N : Int) ^ 2 else (N : Int) ^ 2 - 1 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' N
  · have h1 : 2 * k / 2 = k := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    rw [h1, h2]
    have : ((2 * k : Nat) : Int) % 2 = 0 := by omega
    rw [if_pos this]; push_cast; ring
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2]
    have : ¬ (((2 * k + 1 : Nat) : Int) % 2 = 0) := by omega
    rw [if_neg this]; push_cast; ring

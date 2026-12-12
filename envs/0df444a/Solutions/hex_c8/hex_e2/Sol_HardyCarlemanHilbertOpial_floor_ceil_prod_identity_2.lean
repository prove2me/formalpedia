-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.floor_ceil_prod_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:42:34.068681+00:00
-- url     : https://prove2.me/submissions/411b8e0d-ea30-4630-bdea-a86b1e418ef9

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (N : Nat) :
    4 * ((N / 2 : Nat) : Int) * (((N + 1) / 2 : Nat) : Int)
      = if (N : Int) % 2 = 0 then (N : Int) ^ 2 else (N : Int) ^ 2 - 1 := by
  by_cases he : N % 2 = 0
  · have h1 : (N : Int) % 2 = 0 := by omega
    have h2 : ((N / 2 : Nat) : Int) = (((N + 1) / 2 : Nat) : Int) := by omega
    have h3 : (N : Int) = 2 * ((N / 2 : Nat) : Int) := by omega
    simp only [h1, ↓reduceIte]; grind
  · have h1 : ¬ ((N : Int) % 2 = 0) := by omega
    have h2 : (((N + 1) / 2 : Nat) : Int) = ((N / 2 : Nat) : Int) + 1 := by omega
    have h3 : (N : Int) = 2 * ((N / 2 : Nat) : Int) + 1 := by omega
    simp only [h1, ↓reduceIte]; grind

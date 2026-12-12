-- Prove2me | solution 1 for YM245Core.d4_site_reflection_parity_and_chessboard_orbit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:58:43.848742+00:00
-- url     : https://prove2.me/submissions/bddcd8bb-c002-4f85-9f60-476fae76efe3

import Definitions.hex_58.hex_cf.Def_Core_8APBST

open YM245Core

theorem solution
    (x0 x1 x2 x3 m : Int) (hpar : (x0 + x1 + x2 + x3) % 2 = 0) (L : Nat) :
    ((2 * m - x0) + x1 + x2 + x3) % 2 = 0 ∧
    (x0 + (2 * m - x1) + x2 + x3) % 2 = 0 ∧
    (x0 + x1 + (2 * m - x2) + x3) % 2 = 0 ∧
    (x0 + x1 + x2 + (2 * m - x3)) % 2 = 0 ∧
    (2 * L) ^ 3 * L = 8 * L ^ 4 ∧
    (2 * L) ^ 4 = 2 * (8 * L ^ 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · rw [Nat.mul_pow, Nat.mul_assoc]
    rfl
  · rw [Nat.mul_pow]
    change 16 * L ^ 4 = 2 * (8 * L ^ 4)
    omega

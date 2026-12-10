-- Prove2me | solution 1 for LatinSquareMOLSSNFCore.t13_bezout_squares_coprime
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:13:33.190203+00:00
-- url     : https://prove2.me/submissions/416aff63-933e-4751-ac98-910cd7e74a63

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem solution (n : Nat) (hn : 1 ≤ n) :
    (4 * (n * n)) - (2 * n - 1) * (2 * n + 1) = 1 := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : 4 * ((m + 1) * (m + 1)) = 4 * (m * m) + 8 * m + 4 := by
      simp [Nat.add_mul, Nat.mul_add]
      omega
    have hmul : (2 * m) * (2 * m) = 4 * (m * m) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm m 2 m, ← Nat.mul_assoc 2 2 (m * m)]
    have hr : (2 * (m + 1) - 1) * (2 * (m + 1) + 1) = 4 * (m * m) + 8 * m + 3 := by
      have ha : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have hb : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      rw [ha, hb]
      simp [Nat.add_mul, Nat.mul_add, hmul]
      omega
    rw [hm, hr]
    omega

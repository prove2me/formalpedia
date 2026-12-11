-- Prove2me | solution 1 for StrassenSpectrumObstruction.w3_border_rank_and_cube_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:47:04.100208+00:00
-- url     : https://prove2.me/submissions/1d18399c-13f9-4ee9-a80d-76596582dc4e

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem solution (k : Nat) (hk : 1 ≤ k) :
    (∀ e : Int, (1 + e) ^ 3 - 1 = 3 * e + 3 * e ^ 2 + e ^ 3) ∧
    (27 : Nat) ^ k < (32 : Nat) ^ k := by
  refine ⟨fun e => ?_, ?_⟩
  · simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    have hsq : (1 + e) * (1 + e) = 1 + 2 * e + e * e := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
    rw [hsq, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul,
        Int.mul_one, Int.mul_one, Int.mul_one, Int.one_mul, Int.mul_assoc]
    omega
  · cases k with
    | zero => omega
    | succ m =>
        have hmono : ∀ n : Nat, (27 : Nat) ^ n ≤ (32 : Nat) ^ n := by
          intro n; induction n with
          | zero => exact Nat.le_refl 1
          | succ j ih => exact Nat.mul_le_mul ih (by omega)
        have hpos : 0 < (27 : Nat) ^ m := Nat.one_le_pow m 27 (by omega)
        have hle := hmono m
        simp only [Nat.pow_succ]
        have h1 : 27 ^ m * 27 < 27 ^ m * 32 := Nat.mul_lt_mul_of_pos_left (by omega) hpos
        have h2 : 27 ^ m * 32 ≤ 32 ^ m * 32 := Nat.mul_le_mul_right 32 hle
        exact Nat.lt_of_lt_of_le h1 h2

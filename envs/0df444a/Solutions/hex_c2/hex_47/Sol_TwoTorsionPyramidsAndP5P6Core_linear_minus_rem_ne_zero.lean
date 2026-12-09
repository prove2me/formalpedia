-- Prove2me | solution 1 for TwoTorsionPyramidsAndP5P6Core.linear_minus_rem_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:55:34.644379+00:00
-- url     : https://prove2.me/submissions/0c4ae317-9f40-4b2b-a959-245b088dab43

import Definitions.hex_6e.hex_9b.Def_TwoTorsionPyramidsAndP5P6Core_8WSTV9

open TwoTorsionPyramidsAndP5P6Core

theorem solution (a : Int) (M r : Nat) (hr1 : 1 ≤ r) (hrM : r < M) :
    a * (M : Int) - (r : Int) ≠ 0 := by
  intro h
  cases a with
  | ofNat n =>
    cases n with
    | zero =>
      have hz : Int.ofNat 0 * (M : Int) = 0 := Int.zero_mul _
      omega
    | succ k =>
      have hmul : Int.ofNat (k + 1) * (M : Int) = (((k + 1) * M : Nat) : Int) := rfl
      have hle : M ≤ (k + 1) * M := by
        have h1 : 1 * M ≤ (k + 1) * M := Nat.mul_le_mul_right M (Nat.succ_pos k)
        simpa using h1
      omega
  | negSucc n =>
    have hmul : Int.negSucc n * (M : Int) = -(((n + 1) * M : Nat) : Int) := by
      rw [Int.negSucc_eq]
      have hcast : ((n : Int) + 1) = ((n + 1 : Nat) : Int) := by omega
      rw [hcast, Int.neg_mul]
      rfl
    omega

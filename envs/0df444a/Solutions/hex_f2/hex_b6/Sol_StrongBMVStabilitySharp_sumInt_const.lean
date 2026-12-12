-- Prove2me | solution 1 for StrongBMVStabilitySharp.sumInt_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:42:45.298336+00:00
-- url     : https://prove2.me/submissions/81d57ff8-671f-471a-9d43-35a00f684b1c

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (n : Nat) (c : Int) : sumInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    rw [sumInt, ih]
    push_cast
    rw [Int.add_mul, Int.one_mul]

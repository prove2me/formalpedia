-- Prove2me | solution 1 for StrongBMVStabilitySharp.sumInt_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:42:43.521776+00:00
-- url     : https://prove2.me/submissions/1839f504-2350-4dc2-819b-2501e4f7fe99

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (n : Nat) (f : Nat → Int) (c : Int) :
    sumInt n (fun i => f i * c) = sumInt n f * c := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    rw [sumInt, sumInt, ih, Int.add_mul]

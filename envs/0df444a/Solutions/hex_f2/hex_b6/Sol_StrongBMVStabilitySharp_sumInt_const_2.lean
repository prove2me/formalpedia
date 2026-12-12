-- Prove2me | solution 2 for StrongBMVStabilitySharp.sumInt_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:43:40.075472+00:00
-- url     : https://prove2.me/submissions/60ede4f5-08a2-4896-a1e1-0a8f1fde9f88

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (n : Nat) (c : Int) : sumInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt, ih]
    have hc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hc, Int.add_mul, Int.one_mul]

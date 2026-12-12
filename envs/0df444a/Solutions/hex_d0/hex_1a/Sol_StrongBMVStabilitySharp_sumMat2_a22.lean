-- Prove2me | solution 1 for StrongBMVStabilitySharp.sumMat2_a22
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:43:23.578387+00:00
-- url     : https://prove2.me/submissions/d4cc2582-0ff0-41bb-a950-29a3c3f82290

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (n : Nat) (f : Nat → Mat2) :
    (sumMat2 n f).a22 = sumInt n (fun i => (f i).a22) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumMat2, sumInt, Mat2.add, ih]

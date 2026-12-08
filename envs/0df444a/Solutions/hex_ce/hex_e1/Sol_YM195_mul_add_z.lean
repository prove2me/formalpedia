-- Prove2me | solution 1 for YM195.mul_add_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:31:34.125488+00:00
-- url     : https://prove2.me/submissions/57c92266-d6f2-4514-9d0e-b93d232e2a19

import Theorems.hex_97.hex_d9.Thm_YM195_add_assoc_z

open YM195

theorem solution (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    calc
      a * (b + Nat.succ k) = a * (b + k) + a := rfl
      _ = (a * b + a * k) + a := congrArg (· + a) ih
      _ = a * b + (a * k + a) := add_assoc_z (a * b) (a * k) a

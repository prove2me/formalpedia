-- Prove2me | solution 1 for YM195.succ_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:28:48.665869+00:00
-- url     : https://prove2.me/submissions/3568522f-1275-404c-8b12-89718276895a

import Theorems.hex_97.hex_d9.Thm_YM195_add_assoc_z
import Theorems.hex_70.hex_00.Thm_YM195_add_comm_z

open YM195

theorem solution (a b : Nat) : Nat.succ a * b = a * b + b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    calc
      Nat.succ a * Nat.succ k = Nat.succ a * k + Nat.succ a := rfl
      _ = (a * k + k) + Nat.succ a := congrArg (· + Nat.succ a) ih
      _ = Nat.succ ((a * k + k) + a) := rfl
      _ = Nat.succ (a * k + (k + a)) := congrArg Nat.succ (add_assoc_z (a * k) k a)
      _ = Nat.succ (a * k + (a + k)) := congrArg (fun x => Nat.succ (a * k + x)) (add_comm_z k a)
      _ = Nat.succ ((a * k + a) + k) := congrArg Nat.succ (add_assoc_z (a * k) a k).symm
      _ = (a * k + a) + Nat.succ k := rfl

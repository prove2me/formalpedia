-- Prove2me | solution 1 for YM188.my_succ_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:41:05.233928+00:00
-- url     : https://prove2.me/submissions/4fe16b33-e656-4579-9acb-347a8d78c0c4

import Theorems.hex_a9.hex_c2.Thm_YM188_my_add_assoc
import Theorems.hex_9e.hex_ad.Thm_YM188_my_add_comm

open YM188

theorem solution (a : Nat) : ∀ b : Nat, Nat.succ a * b = a * b + b
  | 0 => rfl
  | Nat.succ n =>
      let ih := solution a n
      have h1 : Nat.succ a * Nat.succ n = (a * n + n) + Nat.succ a :=
        congrArg (fun x => x + Nat.succ a) ih
      have h2 : (a * n + n) + Nat.succ a = Nat.succ ((a * n + n) + a) := rfl
      have h3 : (a * n + n) + a = a * n + (n + a) := my_add_assoc (a * n) n a
      have h4 : a * n + (n + a) = a * n + (a + n) := congrArg (fun x => a * n + x) (my_add_comm n a)
      have h5 : a * n + (a + n) = (a * n + a) + n := Eq.symm (my_add_assoc (a * n) a n)
      have h6 : Nat.succ ((a * n + a) + n) = (a * n + a) + Nat.succ n := rfl
      Eq.trans h1 (Eq.trans h2 (Eq.trans (congrArg Nat.succ (Eq.trans h3 (Eq.trans h4 h5))) h6))

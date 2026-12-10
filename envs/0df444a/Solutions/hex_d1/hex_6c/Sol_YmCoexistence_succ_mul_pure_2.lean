-- Prove2me | solution 2 for YmCoexistence.succ_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:24:53.437063+00:00
-- url     : https://prove2.me/submissions/0e1f0d91-6076-41cf-85cc-5bec90dc7c1d

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD
import Theorems.hex_e3.hex_93.Thm_YmCoexistence_add_assoc_pure
import Theorems.hex_6b.hex_ef.Thm_YmCoexistence_add_comm_pure

open YmCoexistence

theorem solution (a b : Nat) : Nat.succ a * b = a * b + b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change Nat.succ a * k + Nat.succ a = a * k + a + Nat.succ k
    rw [ih]
    change Nat.succ ((a * k + k) + a) = Nat.succ ((a * k + a) + k)
    apply congrArg Nat.succ
    rw [add_assoc_pure, add_comm_pure k a, ← add_assoc_pure]

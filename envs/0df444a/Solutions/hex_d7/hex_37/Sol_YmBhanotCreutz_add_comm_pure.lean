-- Prove2me | solution 1 for YmBhanotCreutz.add_comm_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:42:41.579825+00:00
-- url     : https://prove2.me/submissions/452cc4b5-6245-423b-b602-d486ab953ce8

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC
import Theorems.hex_15.hex_21.Thm_YmBhanotCreutz_succ_add_pure
import Theorems.hex_39.hex_a4.Thm_YmBhanotCreutz_zero_add_pure

open YmBhanotCreutz

theorem solution (a b : Nat) : a + b = b + a := by
  induction b with
  | zero =>
    rw [zero_add_pure]
    rfl
  | succ k ih =>
    rw [succ_add_pure]
    exact congrArg Nat.succ ih

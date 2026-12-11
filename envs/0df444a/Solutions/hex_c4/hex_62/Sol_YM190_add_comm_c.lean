-- Prove2me | solution 1 for YM190.add_comm_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:47:45.041814+00:00
-- url     : https://prove2.me/submissions/04c4db1a-31d9-4bde-aae8-e2e115eaf17a

import Theorems.hex_3d.hex_3d.Thm_YM190_succ_add_c
import Theorems.hex_9c.hex_07.Thm_YM190_zero_add_c

open YM190

theorem solution (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => exact (zero_add_c a).symm
  | succ k ih => exact Eq.trans (congrArg Nat.succ ih) (succ_add_c k a).symm

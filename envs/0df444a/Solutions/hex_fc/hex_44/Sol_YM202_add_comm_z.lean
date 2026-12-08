-- Prove2me | solution 1 for YM202.add_comm_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T13:32:00.193498+00:00
-- url     : https://prove2.me/submissions/5f4da4e2-46ca-4b6f-8eb6-d8ae1a512946

import Theorems.hex_7b.hex_2d.Thm_YM202_add_comm_zero_z
import Theorems.hex_d7.hex_1d.Thm_YM202_succ_add_z

open YM202

theorem solution (a b : Nat) : a + b = b + a := by
  induction a with
  | zero => exact add_comm_zero_z b
  | succ m ih =>
    rw [succ_add_z, ih]
    rfl

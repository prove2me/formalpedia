-- Prove2me | solution 1 for Airr_9H3VM3.add_comm_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:57:57.427359+00:00
-- url     : https://prove2.me/submissions/53185b67-4392-43a7-bed2-fa00566735f3

import Theorems.hex_33.hex_52.Thm_Airr_9H3VM3_succ_add_z

open Airr_9H3VM3

theorem solution (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => exact (Nat.zero_add a).symm
  | succ k ih =>
    calc
      a + (k + 1) = (a + k) + 1 := rfl
      _ = (k + a) + 1 := congrArg (· + 1) ih
      _ = (k + 1) + a := (succ_add_z k a).symm

-- Prove2me | solution 1 for Airr_9MBSZ3.add_sub_cancel_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:00:11.99766+00:00
-- url     : https://prove2.me/submissions/1b7aee5d-2c65-4377-bbbf-80d426282ed5

import Theorems.hex_15.hex_ac.Thm_Airr_9MBSZ3_succ_sub_succ_z

open Airr_9MBSZ3

theorem solution (a : Nat) : ∀ b : Nat, a + b - b = a
  | 0 => rfl
  | b + 1 => (succ_sub_succ_z (a + b) b).trans (solution a b)

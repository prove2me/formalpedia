-- Prove2me | solution 2 for YM190.add_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:49:30.622932+00:00
-- url     : https://prove2.me/submissions/262cc606-48d0-4ce7-87ed-4cf05360afc3

import Theorems.hex_bb.hex_35.Thm_YM190_mul_add_c
import Theorems.hex_71.hex_b7.Thm_YM190_mul_comm_c

open YM190

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [mul_comm_c, mul_add_c, mul_comm_c c a, mul_comm_c c b]

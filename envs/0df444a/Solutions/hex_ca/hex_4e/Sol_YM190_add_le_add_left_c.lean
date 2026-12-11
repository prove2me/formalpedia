-- Prove2me | solution 1 for YM190.add_le_add_left_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:51:21.683475+00:00
-- url     : https://prove2.me/submissions/b86b6b67-166c-4b10-9e50-6e89c8131f75

import Theorems.hex_c4.hex_62.Thm_YM190_add_comm_c
import Theorems.hex_d3.hex_b7.Thm_YM190_add_le_add_right_c

open YM190

theorem solution {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  rw [add_comm_c c a, add_comm_c c b]
  exact add_le_add_right_c h c

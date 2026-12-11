-- Prove2me | solution 1 for YM183.nat_add_le_add_left_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:42:23.431638+00:00
-- url     : https://prove2.me/submissions/8cbb5617-fb63-41bd-9736-4326c3c59e6a

import Theorems.hex_90.hex_7e.Thm_YM183_nat_add_le_add_right_c

open YM183

theorem solution (c a b : Nat) (h : a ≤ b) : c + a ≤ c + b := by
  rw [Nat.add_comm c a, Nat.add_comm c b]
  exact nat_add_le_add_right_c a b c h

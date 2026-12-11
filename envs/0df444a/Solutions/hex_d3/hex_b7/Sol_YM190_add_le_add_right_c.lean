-- Prove2me | solution 1 for YM190.add_le_add_right_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:51:05.014939+00:00
-- url     : https://prove2.me/submissions/15990fca-1d32-4039-81b0-aba1de861976

import Theorems.hex_56.hex_e8.Thm_YM190_succ_le_succ_c

open YM190

theorem solution {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  induction c with
  | zero => exact h
  | succ k ih => exact succ_le_succ_c ih

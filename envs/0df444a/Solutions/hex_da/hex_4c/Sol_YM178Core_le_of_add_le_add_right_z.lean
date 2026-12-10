-- Prove2me | solution 1 for YM178Core.le_of_add_le_add_right_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:34:21.620008+00:00
-- url     : https://prove2.me/submissions/48f17713-fb4c-4d5c-b08d-e8200d25ac01

theorem solution {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.le_of_succ_le_succ h)

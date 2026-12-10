-- Prove2me | solution 1 for YM188.my_add_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:38:56.778919+00:00
-- url     : https://prove2.me/submissions/a3ea2a1d-8501-47c8-a59e-7da29b1b802a

theorem solution (a b : Nat) : a + Nat.succ b = Nat.succ (a + b) := rfl

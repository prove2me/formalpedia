-- Prove2me | solution 1 for YM192Core.succ_add_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:39:31.448037+00:00
-- url     : https://prove2.me/submissions/4573e8e1-af7a-4d80-83c8-e03b2111fbbc

theorem solution (a : Nat) : ∀ b : Nat, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (solution a b)

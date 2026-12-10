-- Prove2me | solution 2 for YM191Core.zero_add_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:30:07.608206+00:00
-- url     : https://prove2.me/submissions/40e0e45a-b261-453d-8107-ac85b211fdfc

theorem solution : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (solution a)

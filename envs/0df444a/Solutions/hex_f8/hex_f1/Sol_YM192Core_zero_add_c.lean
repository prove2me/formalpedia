-- Prove2me | solution 1 for YM192Core.zero_add_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:39:14.69771+00:00
-- url     : https://prove2.me/submissions/8db43d48-1cc5-4fae-82f4-728d6a470a17

theorem solution : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (solution a)

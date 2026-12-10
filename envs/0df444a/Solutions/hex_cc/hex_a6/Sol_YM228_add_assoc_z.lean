-- Prove2me | solution 1 for YM228.add_assoc_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:18:59.356133+00:00
-- url     : https://prove2.me/submissions/7990e658-5d84-40c4-ac72-36a9b6d6c37b

theorem solution (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (solution a b c)

-- Prove2me | solution 1 for Airr_82VRRK.my_succ_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:18:52.85143+00:00
-- url     : https://prove2.me/submissions/e906d9b0-e569-48dd-b5dc-ebd2d7d1593b

theorem solution (a : Nat) : ∀ b : Nat, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (solution a b)

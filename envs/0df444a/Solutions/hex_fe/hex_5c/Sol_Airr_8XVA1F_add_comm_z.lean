-- Prove2me | solution 1 for Airr_8XVA1F.add_comm_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:40:25.826134+00:00
-- url     : https://prove2.me/submissions/74827e0c-683f-4e52-a53f-436ba8e27ec0

theorem solution (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (Nat.zero_add a).symm
  | b + 1 =>
    have ih := solution a b
    have h1 : a + (b + 1) = (a + b) + 1 := rfl
    have h2 : (b + a) + 1 = (b + 1) + a := (Nat.succ_add b a).symm
    h1.trans ((congrArg Nat.succ ih).trans h2)

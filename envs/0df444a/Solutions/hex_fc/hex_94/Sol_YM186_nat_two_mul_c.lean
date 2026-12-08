-- Prove2me | solution 1 for YM186.nat_two_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:09:31.530588+00:00
-- url     : https://prove2.me/submissions/53193a99-c08a-48d8-8ff5-08df46167a00

theorem solution (n : Nat) : 2 * n = n + n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    calc
      2 * (k + 1) = 2 * k + 2 := rfl
      _ = (k + k) + 2 := congrArg (fun x => x + 2) ih
      _ = (k + 1) + (k + 1) := by
        -- (k + k) + 2 = (k + k + 1) + 1 = (k + (k + 1)) + 1 = (k + 1) + (k + 1)
        have hstep : ∀ x y : Nat, (x + y) + 1 = (x + 1) + y := by
          intro x y
          induction y with
          | zero => rfl
          | succ m ihm => exact congrArg Nat.succ ihm
        exact hstep k (k + 1)

-- Prove2me | solution 1 for YM218.sun_determinant_floor_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:50:50.334922+00:00
-- url     : https://prove2.me/submissions/dfb2b1c8-ac31-4904-b026-3b0cc31e4fdd

theorem solution :
    ∀ n : Nat, (n + 2) > (n + 1) ∧
    (2 * 4 = 8 ∧ 4 * 2 = 8 ∧ 7 * 100 = 4 * 175) := by
  intro n
  refine ⟨Nat.lt_succ_self (n + 1), ⟨rfl, rfl, rfl⟩⟩

-- Prove2me | solution 1 for VextCinCvKstringCerts.interpolation_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:34:49.799374+00:00
-- url     : https://prove2.me/submissions/0cb09da6-11f6-4f2e-a220-84f5e27cee4c

theorem solution :
    (6 + 4 = 10) ∧
    (6 * 5 = 3 * 10) ∧
    (6 + 30 = 36) ∧
    (6 * 6 = 36) ∧
    (Nat.blt 4 5 = true) ∧
    (Nat.blt 36 125 = true) ∧
    (6 + 78 = 84) ∧
    (6 * 14 = 84) ∧
    (Nat.blt 7 (5 * 14) = true) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Prove2me | solution 1 for YM219.blocking_dispersion_variances
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:48:13.226889+00:00
-- url     : https://prove2.me/submissions/f5dfd6ff-94a8-4ef0-bce9-855d73def492

theorem solution :
    12 * 4 + 3 * 16 = 96 ∧ 96 * 3 = 36 * 8 ∧
    4 * 4 + 2 * 16 = 48 ∧ 48 = 16 * 3 ∧
    6 * 4 + 15 * 16 = 264 ∧
    15 * 16 = 240 ∧ 240 * 3 = 36 * 20 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

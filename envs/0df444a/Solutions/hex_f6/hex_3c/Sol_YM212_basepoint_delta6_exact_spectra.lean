-- Prove2me | solution 1 for YM212.basepoint_delta6_exact_spectra
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:47:21.919073+00:00
-- url     : https://prove2.me/submissions/1bb218ba-6e66-48dc-9fa5-f56150568e20

theorem solution :
    (6 + 6 + 6 = 18) ∧
    (3 + 6 + 9 = 18) ∧
    (0 + 9 + 9 = 18) ∧
    (3 + 3 + 3 = 9) ∧
    (0 + 5 + 5 = 10) ∧
    (6 + 8 + 8 = 22) ∧
    (9 * 18 = 162) ∧
    (10 < 22) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

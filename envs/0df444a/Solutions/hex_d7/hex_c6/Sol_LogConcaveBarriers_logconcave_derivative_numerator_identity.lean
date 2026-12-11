-- Prove2me | solution 1 for LogConcaveBarriers.logconcave_derivative_numerator_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:41:36.621458+00:00
-- url     : https://prove2.me/submissions/5268c2fb-5791-4db7-8293-78bfa924759b

theorem solution (lam t2 : Int) :
    12 * (1 - 4 * t2) - 8 * lam * (1 + 4 * t2) =
    4 * ((3 - 2 * lam) - (12 + 8 * lam) * t2) := by
  simp only [Int.mul_sub, Int.mul_add, Int.add_mul, Int.mul_one]
  have h1 : 8 * lam * (4 * t2) = 32 * (lam * t2) := by ac_rfl
  have h2 : 4 * (8 * lam * t2) = 32 * (lam * t2) := by ac_rfl
  rw [h1, h2]
  omega

-- Prove2me | solution 1 for SpectralBraess.psi_constant_term_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:06:12.634832+00:00
-- url     : https://prove2.me/submissions/07643ac3-a8a5-49a4-ad0b-27b7844bba5a

theorem solution (r s lam : Int) :
    (lam * r + 1) * (lam * s + 1) - 1 = lam * (lam * (r * s) + r + s) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
  have e1 : lam * r * (lam * s) = lam * (lam * (r * s)) := by ac_rfl
  rw [e1]; omega

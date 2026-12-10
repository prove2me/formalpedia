-- Prove2me | solution 1 for SpectralBraess.regular_localization_strict_improvement
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:07:08.744013+00:00
-- url     : https://prove2.me/submissions/a979aac7-5a98-42c3-9b2e-e354171444a9

theorem solution (r W : Int) (hW : 0 < W) :
    r * (2 * r + 2 + W) < (2 * r + W) * (r + 1) := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_one]
  have e : r * (2 * r) = 2 * r * r := by ac_rfl
  rw [e, Int.mul_comm W r]
  omega

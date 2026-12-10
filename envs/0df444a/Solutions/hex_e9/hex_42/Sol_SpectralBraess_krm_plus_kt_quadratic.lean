-- Prove2me | solution 1 for SpectralBraess.krm_plus_kt_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:06:23.796967+00:00
-- url     : https://prove2.me/submissions/f57eae3e-0b17-4990-8496-5927883aaf2a

theorem solution (r t m L : Int) :
    let q := r + t - 1
    t * q * (1 - L) + m * (r - q * L) * (1 - L) + (m - t) * (r - q * L) =
    m * q * (L * L) - m * (r + 2 * q) * L + (2 * m * r + t * (t - 1)) := by
  simp only
  let q := r + t - 1
  change t * q * (1 - L) + m * (r - q * L) * (1 - L) + (m - t) * (r - q * L) =
         m * q * (L * L) - m * (r + 2 * q) * L + (2 * m * r + t * (t - 1))
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_one]
  have hqr : t * q - t * r = t * t - t := by
    dsimp [q]; rw [Int.mul_sub, Int.mul_add, Int.mul_one]; omega
  have e1 : m * (q * L) * L = m * q * (L * L) := by ac_rfl
  have e2 : m * (q * L) = m * q * L := by ac_rfl
  have e3 : m * (2 * q) * L = 2 * (m * q * L) := by ac_rfl
  have e4 : t * (q * L) = t * q * L := by ac_rfl
  have e5 : 2 * m * r = 2 * (m * r) := by ac_rfl
  rw [e1, e2, e3, e4, e5]
  omega

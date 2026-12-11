-- Prove2me | solution 1 for SchmidtHolonomyMatching.T11_paw_charpoly_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:34:55.454999+00:00
-- url     : https://prove2.me/submissions/36fcbb51-7bf0-4477-a199-aee43f0138a4

theorem solution (d L : Int) :
    (d * L - 2 * d) * (d * L - (d + 1)) - 4
    = d * L * (d * L) - (3 * d + 1) * (d * L) + (2 * d * d + 2 * d - 4) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul, Int.mul_assoc]
  have c1 : L * d = d * L := Int.mul_comm L d
  rw [c1]
  omega

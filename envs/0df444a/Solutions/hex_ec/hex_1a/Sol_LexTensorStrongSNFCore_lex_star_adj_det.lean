-- Prove2me | solution 1 for LexTensorStrongSNFCore.lex_star_adj_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:00:46.763148+00:00
-- url     : https://prove2.me/submissions/38023634-7e72-4c18-aae8-ff6b925bef67

theorem solution (a : Int) :
    a * a - (a + 1) * (a + 1) = -(2 * a + 1) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

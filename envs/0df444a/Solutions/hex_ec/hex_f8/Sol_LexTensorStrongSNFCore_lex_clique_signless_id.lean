-- Prove2me | solution 1 for LexTensorStrongSNFCore.lex_clique_signless_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:00:29.534762+00:00
-- url     : https://prove2.me/submissions/d9b68764-02df-4dc3-8164-00843358cbc9

theorem solution (d a m : Int) :
    (m * d + (m - 2)) + m * (a + 1) = m * (d + a) + 2 * (m - 1) := by
  rw [Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_sub, Int.mul_one]
  omega

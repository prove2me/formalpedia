-- Prove2me | solution 1 for LexTensorStrongSNFCore.lex_clique_adj_poly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:59:44.153954+00:00
-- url     : https://prove2.me/submissions/10fec341-d3fd-4353-847d-344a4e246631

theorem solution (a m : Int) :
    (-1) + m * (a + 1) = m * a + (m - 1) := by
  rw [Int.mul_add, Int.mul_one]
  omega

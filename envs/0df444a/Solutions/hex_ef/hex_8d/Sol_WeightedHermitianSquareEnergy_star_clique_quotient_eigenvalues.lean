-- Prove2me | solution 1 for WeightedHermitianSquareEnergy.star_clique_quotient_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:53:02.781621+00:00
-- url     : https://prove2.me/submissions/3c646daa-a54b-4d1c-bef7-e694ebbca1af

theorem solution (m : Int) :
    (m * m * m) + (-m) = m * m * m - m ∧
    (m * m * m) * (-m) = -(m * m * m * m) := by
  constructor
  · omega
  · rw [Int.mul_neg]

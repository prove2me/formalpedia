-- Prove2me | solution 1 for QuantumCloningEstimation.free_anticlone_pigeonhole_impossibility
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:13:13.216207+00:00
-- url     : https://prove2.me/submissions/cbbd5a36-0a45-4274-8007-0acb604e5907

theorem solution (d K L lam1 : Int)
    (hd : 2 ≤ d) (hL : (d - 1) * (K - 1) < L)
    (hsum : (K - 1) + L ≤ d * lam1) :
    K ≤ lam1 := by
  have heq : (K - 1) + (d - 1) * (K - 1) = d * (K - 1) := by grind
  have hlt : d * (K - 1) < d * lam1 := by omega
  by_cases hok : K ≤ lam1
  · exact hok
  · have hmul : 0 ≤ d * ((K - 1) - lam1) := Int.mul_nonneg (by omega) (by omega)
    have hdiff : d * (K - 1) - d * lam1 = d * ((K - 1) - lam1) := by grind
    omega

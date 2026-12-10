-- Prove2me | solution 2 for BrauerEPRMatching.excess_polytope_to_energy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:56:25.618094+00:00
-- url     : https://prove2.me/submissions/220ada37-2b04-44cb-9b40-4e831d769cb7

theorem solution (d sum_dy cardF r : Int)
    (h_excess : sum_dy - cardF ≤ (d - 1) * r) :
    sum_dy ≤ cardF + (d - 1) * r := by
  omega

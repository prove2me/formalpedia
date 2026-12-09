-- Prove2me | solution 1 for FrontierF132.even_cycle_nullity_conservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:01:24.260564+00:00
-- url     : https://prove2.me/submissions/36c1651d-ec87-4267-8198-a18a874e8f42

theorem solution (N S_E : Nat) (h : S_E + 1 ≤ N) :
    (S_E + 1) + (N - 1 - S_E) = N := by
  omega

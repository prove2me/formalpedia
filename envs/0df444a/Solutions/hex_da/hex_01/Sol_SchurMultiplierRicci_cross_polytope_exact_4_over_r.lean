-- Prove2me | solution 1 for SchurMultiplierRicci.cross_polytope_exact_4_over_r
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:05:48.548238+00:00
-- url     : https://prove2.me/submissions/3b8f7047-5e18-4fe6-b512-e491bd047f06

theorem solution (r : Nat) (hr : 2 ≤ r) :
    1 * 4 ≤ r * 2 ∧
    (4 : Nat) * r = r * 4 := by
  omega

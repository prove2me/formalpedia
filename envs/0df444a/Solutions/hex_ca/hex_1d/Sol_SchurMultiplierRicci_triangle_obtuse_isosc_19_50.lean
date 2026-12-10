-- Prove2me | solution 1 for SchurMultiplierRicci.triangle_obtuse_isosc_19_50
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:05:03.557835+00:00
-- url     : https://prove2.me/submissions/908090c1-4afb-4fc2-83ea-799fa9c3e2ce

theorem solution :
    (50 + (-31) : Int) = 19 ∧
    19 * (50 * 19) < (50 * 50 + (-31) * (-31)) * 50 := by
  decide

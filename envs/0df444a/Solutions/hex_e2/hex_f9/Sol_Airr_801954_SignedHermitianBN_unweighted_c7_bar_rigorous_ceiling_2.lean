-- Prove2me | solution 2 for Airr_801954.SignedHermitianBN.unweighted_c7_bar_rigorous_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:09:01.970498+00:00
-- url     : https://prove2.me/submissions/3d67b8cf-1a4e-4643-8b37-38106c4b78a3

theorem solution :
    let u_ub : Int := 18020 * 18020 + 18020 * 10000 - 2 * 10000 * 10000
    3 * u_ub ^ 2 < 2 * 14 * (10000 * 10000) ^ 2 := by decide

-- Prove2me | solution 2 for F140GrassmannPolarSNF.w5_q45_exact_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:50:08.212857+00:00
-- url     : https://prove2.me/submissions/a2fdbfe3-eb3b-4fd1-bce4-4074011ff415

theorem solution :
    (5 + 1) * (5 * 5 + 1) = 156 ∧
    (5 * (5 - 1) * (5 - 1) : Int) / 2 = 40 ∧
    (5 * 5 + 1) * (5 + 1) * (5 + 1) = 936 := by decide

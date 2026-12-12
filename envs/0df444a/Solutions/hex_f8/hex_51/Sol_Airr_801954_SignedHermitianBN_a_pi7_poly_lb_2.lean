-- Prove2me | solution 2 for Airr_801954.SignedHermitianBN.a_pi7_poly_lb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:08:33.945677+00:00
-- url     : https://prove2.me/submissions/a423b146-c0ec-4fd0-bcc9-64dec40d1098

theorem solution :
    (18019 : Int) ^ 3 - 18019 ^ 2 * 10000 - 2 * 18019 * 10000 ^ 2 + 10000 ^ 3 < 0 := by decide

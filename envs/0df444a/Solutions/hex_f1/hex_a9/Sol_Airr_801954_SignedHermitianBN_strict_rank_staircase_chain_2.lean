-- Prove2me | solution 2 for Airr_801954.SignedHermitianBN.strict_rank_staircase_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:12:35.972977+00:00
-- url     : https://prove2.me/submissions/d77f7d17-8a0e-4c32-8bcf-d4cd25393612

theorem solution :
    1 * 10000 < 2 * 5236 ∧
    5236 < 5245 ∧
    5245 < 5337 ∧
    5337 * 16 < 10000 * 9 ∧
    9 * 7 < 16 * 4 ∧
    4 * 44 < 7 * 27 ∧
    27 * 25 < 44 * 16 := by decide

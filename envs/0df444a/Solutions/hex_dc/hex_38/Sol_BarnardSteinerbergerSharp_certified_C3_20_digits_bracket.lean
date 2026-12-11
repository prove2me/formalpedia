-- Prove2me | solution 1 for BarnardSteinerbergerSharp.certified_C3_20_digits_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:52:47.204677+00:00
-- url     : https://prove2.me/submissions/4b036946-b418-4e63-bfcd-c515a00617a8

theorem solution :
    (80558985192073900288 : Int) < 80558985192073900289 ∧
    (80558985192073900289 : Int) * 100 < 87 * 100000000000000000000 := by decide

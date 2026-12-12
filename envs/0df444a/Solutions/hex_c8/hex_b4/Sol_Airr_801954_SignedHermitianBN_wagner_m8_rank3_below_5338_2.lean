-- Prove2me | solution 2 for Airr_801954.SignedHermitianBN.wagner_m8_rank3_below_5338
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:11:51.474801+00:00
-- url     : https://prove2.me/submissions/95da22d3-12bb-42e5-af2a-7bfc485100a3

theorem solution :
    let lhs : Int := 25 * 10000 ^ 2 - (16 * 5338 - 7 * 10000) ^ 2
    lhs ^ 2 < 512 * (10000 : Int) ^ 4 := by decide

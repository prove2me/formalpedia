-- Prove2me | solution 1 for BarnardSteinerbergerSharp.region_III_vw_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:48:17.612615+00:00
-- url     : https://prove2.me/submissions/64b4980d-76de-420f-8067-97d1a0cdf4f6

theorem solution (c s : Int) : (c + s) + (c - s) = 2 * c := by omega

-- Prove2me | solution 1 for BarnardSteinerbergerSharp.indicator_lt_parabola_lt_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:54:05.177933+00:00
-- url     : https://prove2.me/submissions/251393dc-bc5a-4c3b-bfb0-006dbbfa4cde

theorem solution :
    (16 : Int) * 10240 < 6627 * 27 ∧
    (6627 : Int) * 10000 * 10000 < 8055 * 8055 * 10240 := by decide

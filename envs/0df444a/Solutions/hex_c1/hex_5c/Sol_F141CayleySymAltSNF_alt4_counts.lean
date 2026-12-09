-- Prove2me | solution 1 for F141CayleySymAltSNF.alt4_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:22:08.621753+00:00
-- url     : https://prove2.me/submissions/66e2aaec-a842-41d9-bbe4-8e98dffb089a

theorem solution :
    (6 + 2 + 1 + 3 : Int) = 12 ∧
    (6 + 1 + 1 + 1 + 2 + 1 : Int) = 12 ∧
    (6 + 2 + 1 + 2 + 1 : Int) = 12 ∧
    (9 + 2 + 1 : Int) = 12 := by decide

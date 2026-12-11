-- Prove2me | solution 1 for QuantumCloningEstimation.gegenbauer_d3_N3_beats_univ_strict
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:18:05.264548+00:00
-- url     : https://prove2.me/submissions/72cd8dd0-11b6-4786-94d0-59ccdc1a994e

theorem solution :
    (2 * 2 * 70 : Int) > 7 * 7 ∧
    (70 * 70 - 4 * 63 * 15 : Int) = 16 * 70 := by
  omega

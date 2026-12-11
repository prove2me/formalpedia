-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T15_saturating_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:03:13.412919+00:00
-- url     : https://prove2.me/submissions/00e428cf-b444-44c3-8e56-c30d06482251

theorem solution (k : Int) :
    (3 * (3 * k + 1) < 4 * (k + 1) ↔ 5 * k < 1) ∧
    (2 * (3 * k + 1) < 4 * (k + 1) ↔ k < 1) := by
  constructor <;> constructor <;> intro h <;> omega

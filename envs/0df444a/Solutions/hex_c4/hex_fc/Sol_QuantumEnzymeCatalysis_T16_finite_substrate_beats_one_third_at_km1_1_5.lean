-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T16_finite_substrate_beats_one_third_at_km1_1_5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:03:30.142739+00:00
-- url     : https://prove2.me/submissions/36d7ee1a-c5f2-4fad-8e8f-0b8a7c31f99a

theorem solution :
    (96309 * 3 < 305809) ∧ (96309 * 16 = 1540944) ∧ (305809 * 16 = 4892944) ∧
    (2212 * 2212 = 4892944) ∧ (4892944 - 3352000 = 1540944) := by
  decide

-- Prove2me | solution 1 for QuantumBiologicalClocks.T16_zero_dephasing_ntick_equals_four
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:16:19.256683+00:00
-- url     : https://prove2.me/submissions/9ccee89a-3343-4a2e-b5dd-988324c5dc9a

theorem solution :
    ((1 + 0 + 1) * (1 + 0 + 1)) = 4 * ((1 + 0 + 1) * (1 + 0 + 1) - (3 + 0) * 1) := by
  decide

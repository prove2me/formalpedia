-- Prove2me | solution 2 for QuantumGeneRegulation.T36_simultaneous_enaqt_and_burst_silencing
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:11:34.686849+00:00
-- url     : https://prove2.me/submissions/6882db0e-11f7-4155-bfad-fa77075ef56a

import Mathlib
theorem solution :
    (73 > 72) ∧ (23 < 25) ∧ (2 * 10 * 10 - 16 = 184) ∧ (184 * 25 = 23 * 200) ∧ (1 * 20 < 2 * 12) := by
  norm_num

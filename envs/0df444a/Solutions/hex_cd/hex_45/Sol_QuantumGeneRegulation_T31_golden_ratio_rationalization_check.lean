-- Prove2me | solution 1 for QuantumGeneRegulation.T31_golden_ratio_rationalization_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:08:46.769845+00:00
-- url     : https://prove2.me/submissions/1003af5d-a8b3-4aa2-9f15-5b1f71acf1f0

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

theorem solution :
    (6 * 3 + 2 * 5 = 28) ∧ (6 * 1 + 2 * 3 = 12) ∧
    (10 * 5 - 22 * 1 = 28) ∧ (10 * 1 - 22 * 1 = -12) := by
  norm_num

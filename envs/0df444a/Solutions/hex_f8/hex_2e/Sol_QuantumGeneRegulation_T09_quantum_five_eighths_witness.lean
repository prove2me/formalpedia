-- Prove2me | solution 1 for QuantumGeneRegulation.T09_quantum_five_eighths_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:00:29.370253+00:00
-- url     : https://prove2.me/submissions/2b446861-6718-4afd-8fad-6fef5f06ba8e

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
theorem solution : (5 * 4 < 3 * 8) ∧ (2 * (1 + 1) * (1 + 1) - 3 = 5) ∧ (3 * 4 = 2 * 6) := by norm_num

-- Prove2me | solution 1 for QuantumGeneRegulation.T16_finite_g1_quantum_beats_classical
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:00:12.692467+00:00
-- url     : https://prove2.me/submissions/19d21879-66f0-4f15-8b22-cb943d58ec05

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
theorem solution : (332 * 332 < 8 * 119 * 119) := by norm_num

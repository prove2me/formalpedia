-- Prove2me | solution 2 for QuantumBiologicalClocks.T25_concrete_finite_affinity_tur_violation_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:18:48.155122+00:00
-- url     : https://prove2.me/submissions/b2ada519-c907-4f21-ab6b-2afbb84fa611

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

theorem solution :
    (4 * 25 - 3 * 16) * 5 = 13 * 20 ∧ 11 * 13 < 2 * 5 * 20 := by norm_num

-- Prove2me | solution 1 for QuantumGeneRegulation.T04_classical_finite_g_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:01:03.383519+00:00
-- url     : https://prove2.me/submissions/9f4a97a4-32c0-443d-be68-e6c25e6d54dd

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
theorem solution (a s : Int) :
    (a + 1) * (a + s * s) - a * ((1 + s) * (1 + s)) = (a - s) * (a - s) := by ring

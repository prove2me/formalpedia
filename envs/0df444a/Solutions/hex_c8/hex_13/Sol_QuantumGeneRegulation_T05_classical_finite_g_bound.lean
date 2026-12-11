-- Prove2me | solution 1 for QuantumGeneRegulation.T05_classical_finite_g_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:03:08.269462+00:00
-- url     : https://prove2.me/submissions/b4abb2bc-d80a-4192-9f8e-cfde52602bc7

import Mathlib.Tactic

theorem solution (a s : Int) :
    a * ((1 + s) * (1 + s)) ≤ (a + 1) * (a + s * s) := by
  nlinarith [mul_self_nonneg (a - s)]

-- Prove2me | solution 1 for QuantumGeneRegulation.T34_finite_g_dephasing_nogo_resonant
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:06:00.564189+00:00
-- url     : https://prove2.me/submissions/1be232d9-65a7-4595-99af-3916523412b8

import Mathlib.Tactic

theorem solution (A g : Int) (hA : 2 ≤ A) (hg : 0 ≤ g) :
    A + 2 * g + 2 ≤ 2 * (1 + g) * (A + 2 * g) + 2 * A := by
  nlinarith [mul_nonneg hg (by linarith : (0:Int) ≤ A)]

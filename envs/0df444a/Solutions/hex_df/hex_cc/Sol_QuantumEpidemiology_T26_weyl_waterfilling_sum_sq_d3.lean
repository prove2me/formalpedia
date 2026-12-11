-- Prove2me | solution 1 for QuantumEpidemiology.T26_weyl_waterfilling_sum_sq_d3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:26:23.890799+00:00
-- url     : https://prove2.me/submissions/1b2d144c-6349-448e-91e7-b62239e11590

import Mathlib

theorem solution (a1 a2 a3 u1 u2 u3 : Int)
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
    (b1 : a1 ≤ u1) (b2 : a2 ≤ u2) (b3 : a3 ≤ u3) :
    a1 * a1 + a2 * a2 + a3 * a3 ≤ u1 * u1 + u2 * u2 + u3 * u3 := by
  nlinarith [mul_self_le_mul_self h1 b1, mul_self_le_mul_self h2 b2, mul_self_le_mul_self h3 b3]

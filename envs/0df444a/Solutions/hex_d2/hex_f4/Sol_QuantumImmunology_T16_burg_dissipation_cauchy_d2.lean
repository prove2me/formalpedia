-- Prove2me | solution 1 for QuantumImmunology.T16_burg_dissipation_cauchy_d2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:25:23.446194+00:00
-- url     : https://prove2.me/submissions/c1bb172c-05ce-4569-bdff-5cc958c98af2

import Mathlib.Tactic

theorem solution (l1 l2 : Int) :
    4 * (l1 * l2) ≤ (l1 + l2) * (l1 + l2) := by nlinarith [sq_nonneg (l1 - l2)]

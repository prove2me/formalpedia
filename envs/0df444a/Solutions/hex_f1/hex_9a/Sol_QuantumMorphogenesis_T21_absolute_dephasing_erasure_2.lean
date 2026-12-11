-- Prove2me | solution 2 for QuantumMorphogenesis.T21_absolute_dephasing_erasure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:22:59.218937+00:00
-- url     : https://prove2.me/submissions/01ce1626-4ede-4d40-81e2-feb846f39df9

import Mathlib

theorem solution (g1 g2 a b gp : Int)
    (hcut : (g1 - g2) * (g1 - g2) + (a + b) * (a + b) ≤ (g1 + g2 + 2 * gp) * (g1 + g2 + 2 * gp)) :
    (a + b) * (a + b) ≤ 4 * ((g1 + gp) * (g2 + gp)) := by
  nlinarith [hcut]

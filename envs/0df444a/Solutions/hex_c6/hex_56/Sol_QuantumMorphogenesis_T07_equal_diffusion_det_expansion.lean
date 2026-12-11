-- Prove2me | solution 1 for QuantumMorphogenesis.T07_equal_diffusion_det_expansion
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:15:25.162771+00:00
-- url     : https://prove2.me/submissions/0c8b777b-f568-40ff-82f5-6054472b1b37

import Mathlib

theorem solution (g1 g2 a b D J k2 : Int) :
    (g1 + D * k2) * (g2 + D * k2) - (a + J * k2) * (b - J * k2) =
    (g1 * g2 - a * b) + (D * (g1 + g2) - J * (b - a)) * k2 + (D * D + J * J) * (k2 * k2) := by ring

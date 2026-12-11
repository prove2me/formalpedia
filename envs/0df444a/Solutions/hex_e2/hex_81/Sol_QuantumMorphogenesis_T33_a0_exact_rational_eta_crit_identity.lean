-- Prove2me | solution 1 for QuantumMorphogenesis.T33_a0_exact_rational_eta_crit_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:24:00.134414+00:00
-- url     : https://prove2.me/submissions/c4366bc6-6e2e-44cd-83db-9236378bb2e7

import Mathlib

theorem solution (g b : Int) :
    let A := b * b - 4 * (g * g)
    let B := -4 * g * b
    A * (4 * g * b) + B * (b * b - 4 * (g * g)) = 0 := by
  intro A B; simp only [A, B]; ring

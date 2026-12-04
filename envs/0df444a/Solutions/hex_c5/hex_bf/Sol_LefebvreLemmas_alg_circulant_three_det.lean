-- Prove2me | solution 1 for LefebvreLemmas.alg_circulant_three_det
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:44:45.213629+00:00
-- url     : https://prove2.me/submissions/ca5a27b6-8c6a-4194-b494-0da0d90aa431

import Mathlib

set_option autoImplicit false
theorem solution {R : Type*} [CommRing R] (a b c : R) :
    (!![a, b, c; c, a, b; b, c, a]).det
      = (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) := by
  simp [Matrix.det_fin_three] <;> ring

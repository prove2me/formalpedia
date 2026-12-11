-- Prove2me | solution 1 for QuantumChemotaxis.T35_sos_detuning_nogo
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:03:39.674781+00:00
-- url     : https://prove2.me/submissions/f7b5613d-554b-4b36-83f7-53bbe128e167

import Mathlib.Tactic

theorem solution (A : Int) (hA : 0 ≤ A) :
    A * (A * A) - 2 * (A * A) + A + 2 = A * ((A - 1) * (A - 1)) + 2 ∧
    0 < A * (A * A) - 2 * (A * A) + A + 2 := by
  constructor
  · ring
  · nlinarith [mul_nonneg hA (sq_nonneg (A-1))]

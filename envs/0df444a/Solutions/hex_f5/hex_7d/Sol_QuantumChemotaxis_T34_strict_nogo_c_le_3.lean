-- Prove2me | solution 1 for QuantumChemotaxis.T34_strict_nogo_c_le_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:03:19.716004+00:00
-- url     : https://prove2.me/submissions/743afb8c-2096-40eb-b3e7-10a23b72d4fe

import Mathlib.Tactic

theorem solution (w : Int) (hw : 0 ≤ w) :
    27 * (w * (w + 3)) < 16 * ((1 + w) * ((1 + w) * (1 + w))) := by
  nlinarith [mul_nonneg hw (sq_nonneg (2*w-1)), sq_nonneg (2*w-1)]

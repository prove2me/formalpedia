-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.oneSubExpNonneg
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:11:51.801589+00:00
-- url     : https://prove2.me/submissions/661b1127-6869-445c-acd8-64af0549ba27

import Mathlib
set_option autoImplicit false
theorem solution (t : Real) (ht : 0 ≤ t) :
    0 ≤ 1 - Real.exp (-t) := by
  have h : Real.exp (-t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  linarith

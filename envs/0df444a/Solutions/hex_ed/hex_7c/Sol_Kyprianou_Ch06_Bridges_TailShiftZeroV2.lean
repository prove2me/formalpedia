-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailShiftZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:04:36.684392+00:00
-- url     : https://prove2.me/submissions/2eb3a08a-f7ff-425a-90fe-6e11c3d247c3

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (a : NNReal) : a - 0 = a := by
  simp

-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailLeAddV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:13:20.473151+00:00
-- url     : https://prove2.me/submissions/0942ba78-5a86-4192-bc50-f85320c15f0c

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (a s : NNReal) : a ≤ a + s := by
  simp

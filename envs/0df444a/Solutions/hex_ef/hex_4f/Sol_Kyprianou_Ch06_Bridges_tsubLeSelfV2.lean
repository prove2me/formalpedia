-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tsubLeSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:34:08.810614+00:00
-- url     : https://prove2.me/submissions/591e74a0-48d8-4bed-89d4-5505b2805c1d

import Mathlib
set_option autoImplicit false
open scoped NNReal
theorem solution (a s : NNReal) : a - s ≤ a := by
  exact tsub_le_self

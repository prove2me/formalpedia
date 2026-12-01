-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.withTopCoeLeTopV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:44:21.773156+00:00
-- url     : https://prove2.me/submissions/605f8266-ecfe-468c-a754-16f87620344c

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a : NNReal) : ((a : NNReal) : WithTop NNReal) ≤ ⊤ := by
  exact le_top

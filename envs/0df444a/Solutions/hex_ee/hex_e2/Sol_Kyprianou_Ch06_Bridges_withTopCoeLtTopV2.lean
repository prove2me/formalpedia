-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.withTopCoeLtTopV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:25:25.323538+00:00
-- url     : https://prove2.me/submissions/46667f0b-5c6e-485d-bd81-e014f583dfd9

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (s : NNReal) : (s : WithTop NNReal) < ⊤ := by
  exact WithTop.coe_lt_top s

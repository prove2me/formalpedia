-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailCoeLtTopV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:56:51.116643+00:00
-- url     : https://prove2.me/submissions/57f7c41b-ccc2-4d0f-9941-aa717f611176

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (s : NNReal) : (s : WithTop NNReal) < ⊤ := by
  exact WithTop.coe_lt_top s

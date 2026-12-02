-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.withTopCoeOneV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T08:48:20.07874+00:00
-- url     : https://prove2.me/submissions/12a9bb7d-ef06-42ac-a80b-7ea267e98969

import Mathlib
set_option autoImplicit false

theorem solution : ((1 : NNReal) : WithTop NNReal) = 1 := by
  simp

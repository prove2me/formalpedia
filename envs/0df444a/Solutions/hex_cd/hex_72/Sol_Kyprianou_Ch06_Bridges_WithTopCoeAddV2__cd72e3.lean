-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.WithTopCoeAddV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T14:10:45.349886+00:00
-- url     : https://prove2.me/submissions/254a8261-ca7d-452c-b4c0-30dbc29de3d8

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem solution (a b : NNReal) : ((a + b : NNReal) : WithTop NNReal) = (a : WithTop NNReal) + (b : WithTop NNReal) := by
  simp

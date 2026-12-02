-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.WithTopCoeStrictMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T15:08:55.36395+00:00
-- url     : https://prove2.me/submissions/7bbb211c-48ed-4bc7-a855-afa79b9d7ace

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem solution (s t : NNReal) (h : s < t) : (s : WithTop NNReal) < (t : WithTop NNReal) := by
  exact WithTop.coe_lt_coe.mpr h

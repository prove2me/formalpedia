-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.NNRealTsubSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T14:02:49.396993+00:00
-- url     : https://prove2.me/submissions/ac5e3747-6ec8-4648-bf83-475740c083ef

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem solution (a : NNReal) : a - a = 0 := by
  simp

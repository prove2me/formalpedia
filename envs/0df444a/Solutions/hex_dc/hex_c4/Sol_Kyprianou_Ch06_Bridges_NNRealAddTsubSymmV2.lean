-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.NNRealAddTsubSymmV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T15:05:32.219163+00:00
-- url     : https://prove2.me/submissions/ce162b08-d087-4bde-a77f-5886f5319318

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem solution (a b : NNReal) : (a + b) - a = b := by
  simp

-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftSubLeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:29:08.939545+00:00
-- url     : https://prove2.me/submissions/5f185a26-f953-420a-b58d-79e8202120ae

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b : NNReal) : a - b ≤ a := by
  simp

-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftAddLeLeftV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:39:40.567158+00:00
-- url     : https://prove2.me/submissions/72d1ce42-c9ec-4f0f-a1e5-fc93c2b316ef

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c : NNReal) (h : a ≤ b) : a + c ≤ b + c := by
  gcongr

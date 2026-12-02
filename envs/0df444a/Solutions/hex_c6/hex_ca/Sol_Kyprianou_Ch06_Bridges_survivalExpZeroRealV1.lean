-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalExpZeroRealV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T14:22:39.307899+00:00
-- url     : https://prove2.me/submissions/db845ba8-6a72-4d84-a951-2ebc0d456dce

import Mathlib
set_option autoImplicit false
open Real MeasureTheory
open scoped ENNReal

theorem solution
    (s : Real) : Real.exp (-(0 : Real) * s) = 1 := by
  simp

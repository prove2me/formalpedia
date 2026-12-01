-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.expAtZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:45:40.776219+00:00
-- url     : https://prove2.me/submissions/844a65f3-61c6-4a8a-95db-858425d5cf5d

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (q : Real) : Real.exp (-q * ((0 : NNReal) : Real)) = 1 := by
  have h0 : ((0 : NNReal) : Real) = 0 := NNReal.coe_zero
  rw [h0, mul_zero, Real.exp_zero]

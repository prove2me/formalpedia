-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalAtZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:28:49.67963+00:00
-- url     : https://prove2.me/submissions/6910cc5d-2df7-48e5-9cc5-c448addfd522

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (q : Real) :
    ENNReal.ofReal (Real.exp (-q * 0)) = 1 := by
  simp

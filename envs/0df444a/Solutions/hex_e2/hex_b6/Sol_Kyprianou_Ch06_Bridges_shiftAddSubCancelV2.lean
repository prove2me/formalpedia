-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftAddSubCancelV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:47:40.237166+00:00
-- url     : https://prove2.me/submissions/73fee45f-a674-4fcc-a6a0-92307012d7ec

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (s a : NNReal) (h : s ≤ a) :
    s + (a - s) = a := by
  exact add_tsub_cancel_of_le h

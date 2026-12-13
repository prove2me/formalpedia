-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailShiftPreimageInterMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:28:18.851888+00:00
-- url     : https://prove2.me/submissions/608d6d61-b5c5-450e-94bd-4438b92b5715

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set
theorem solution
    (s : NNReal) (T : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet T → MeasurableSet (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T) ∩ {a : NNReal × ExcursionMarkV2 | s < a.1}) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold ExcursionMarkV2; first | fun_prop | continuity | measurability | simp_all | aesop)

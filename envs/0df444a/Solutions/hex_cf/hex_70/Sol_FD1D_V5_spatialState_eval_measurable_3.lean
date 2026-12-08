-- Prove2me | solution 3 for FD1D.V5.spatialState_eval_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:26:59.25076+00:00
-- url     : https://prove2.me/submissions/241489fe-9ebe-476c-b642-c3c85892377b

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5
theorem solution (j : Fin m) :
    Measurable (fun s : SpatialState m => s j) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold SpatialState; first | fun_prop | continuity | measurability | simp_all | aesop)

-- Prove2me | solution 2 for GlobalTheory.ZetaHalfPlane.measurable_fract_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:42:09.316985+00:00
-- url     : https://prove2.me/submissions/d84c7e09-e4e6-4b62-b6ea-f6c4bce83bbc

import Mathlib
import Definitions.hex_25.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZetaEqSubIntegralFract
import Definitions.hex_db.hex_67.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DifferentiableAtFractInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open Set Filter Topology
open GlobalTheory GlobalTheory.ZetaHalfPlane
theorem solution : Measurable fun t : ℝ => ((Int.fract t : ℝ) : ℂ) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const

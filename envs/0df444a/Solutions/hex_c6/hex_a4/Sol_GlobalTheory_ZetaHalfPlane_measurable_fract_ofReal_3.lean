-- Prove2me | solution 3 for GlobalTheory.ZetaHalfPlane.measurable_fract_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:21:55.133961+00:00
-- url     : https://prove2.me/submissions/b7076995-5d89-44c0-84c5-14aa6fad871d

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop

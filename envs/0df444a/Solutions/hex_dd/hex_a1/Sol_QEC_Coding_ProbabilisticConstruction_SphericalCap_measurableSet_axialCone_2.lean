-- Prove2me | solution 2 for QEC.Coding.ProbabilisticConstruction.SphericalCap.measurableSet_axialCone
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:46.229184+00:00
-- url     : https://prove2.me/submissions/207ece91-806e-4420-9693-f845f738da16

import Definitions.hex_d7.hex_69.Def_QEC_Coding_ProbabilisticConstruction_SphericalCap_AxialCoordinates
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import Definitions.hex_6e.hex_46.Def_QEC_Coding_ProbabilisticConstruction_SphericalCap_ConeSlices
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.ProbabilisticConstruction QEC.Coding.ProbabilisticConstruction.SphericalCap
open MeasureTheory Metric Set
open scoped ENNReal
theorem solution (c : ℝ) : MeasurableSet (axialCone c) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold axialCone; first | fun_prop | continuity | measurability | simp_all | aesop)

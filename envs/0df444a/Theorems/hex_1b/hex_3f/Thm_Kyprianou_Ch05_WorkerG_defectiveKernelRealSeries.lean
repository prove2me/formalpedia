-- Prove2me | Theorems.hex_1b.hex_3f.Thm_Kyprianou_Ch05_WorkerG_defectiveKernelRealSeries
-- name    : Kyprianou.Ch05.WorkerG.defectiveKernelRealSeries
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:34.069639+00:00
-- url     : https://prove2.me/theorems/1b3ffc9c-43f6-506c-b2fa-0f9a9d5e7f11
-- title:
--   Defective kernel real series
-- statement:
--   Match the ENNReal weighted-kernel implementation to the coordinator's real geometric-series formulation of the corrected exercise.
-- source:
--   Kyprianou (2006), Exercise 5.2; source-bound defective ladder-record renewal proof

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open Kyprianou.Ch05
attribute [local instance] Classical.propDecidable

theorem Kyprianou.Ch05.WorkerG.defectiveKernelRealSeries
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (x : ℝ) (A B : Set ℝ) :
    (ENNReal.ofReal r * renewalJointKernel
      (Measure.sum (fun n : ℕ => (ENNReal.ofReal r)^n • renewalConvolutionPower F n))
      F x A B).toReal =
    r * ∑' n : ℕ, r^n * (renewalJointKernel (renewalConvolutionPower F n) F x A B).toReal := by sorry

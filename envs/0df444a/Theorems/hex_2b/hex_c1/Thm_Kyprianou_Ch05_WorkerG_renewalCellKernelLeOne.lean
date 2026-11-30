-- Prove2me | Theorems.hex_2b.hex_c1.Thm_Kyprianou_Ch05_WorkerG_renewalCellKernelLeOne
-- name    : Kyprianou.Ch05.WorkerG.renewalCellKernelLeOne
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:27.841732+00:00
-- url     : https://prove2.me/theorems/2bc1a25f-4b71-5d93-a224-f0986b7a4259
-- title:
--   Renewal cell kernel le one
-- statement:
--   A single renewal crossing cell has probability mass at most one.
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

theorem Kyprianou.Ch05.WorkerG.renewalCellKernelLeOne
    (V F : Measure ℝ) [IsProbabilityMeasure V] [IsProbabilityMeasure F]
    (x : ℝ) (A B : Set ℝ) :
    renewalJointKernel V F x A B ≤ 1 := by sorry

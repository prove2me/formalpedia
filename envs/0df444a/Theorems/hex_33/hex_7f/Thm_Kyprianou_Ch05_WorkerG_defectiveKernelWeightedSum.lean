-- Prove2me | Theorems.hex_33.hex_7f.Thm_Kyprianou_Ch05_WorkerG_defectiveKernelWeightedSum
-- name    : Kyprianou.Ch05.WorkerG.defectiveKernelWeightedSum
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:23.128366+00:00
-- url     : https://prove2.me/theorems/337fd7cc-21d2-5eb2-9b57-0a14d7b02a09
-- title:
--   Defective kernel weighted sum
-- statement:
--   The defective renewal kernel sums survival-weighted crossing cells. The extra factor r pays for the crossing record itself.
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
open Kyprianou.Ch05
attribute [local instance] Classical.propDecidable

theorem Kyprianou.Ch05.WorkerG.defectiveKernelWeightedSum (r : ENNReal) (F : Measure ℝ)
    (x : ℝ) (A B : Set ℝ) :
    r * renewalJointKernel
      (Measure.sum (fun n : ℕ => r^n • renewalConvolutionPower F n))
      F x A B =
    ∑' n : ℕ, r^(n+1) * renewalJointKernel
      (renewalConvolutionPower F n) F x A B := by sorry

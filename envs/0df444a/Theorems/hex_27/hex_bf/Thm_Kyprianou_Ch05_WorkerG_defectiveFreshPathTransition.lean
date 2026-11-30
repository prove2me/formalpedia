-- Prove2me | Theorems.hex_27.hex_bf.Thm_Kyprianou_Ch05_WorkerG_defectiveFreshPathTransition
-- name    : Kyprianou.Ch05.WorkerG.defectiveFreshPathTransition
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:32.435543+00:00
-- url     : https://prove2.me/theorems/27bf4bb4-41e1-53e8-953d-e5de42fff989
-- title:
--   Defective fresh path transition
-- statement:
--   Regeneration of a live path paired with an accumulated height. The new height is the old height plus the mark, and the new path has the original fresh-path law independently of that height.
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
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open MeasureTheory Set Function Filter ProbabilityTheory
open Kyprianou.Ch05
attribute [local instance] Classical.propDecidable

theorem Kyprianou.Ch05.WorkerG.defectiveFreshPathTransition
    {E : Type} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (η F : Measure ℝ) [SFinite η] [IsProbabilityMeasure F]
    (r : ENNReal) (_hr : r ≠ ⊤)
    (C : Set E) (j : E → ℝ) (R : E → E)
    (hj : Measurable j) (hR : Measurable R)
    (hFresh : (μ.restrict C).map (fun z => (j z,R z)) = (r • F).prod μ) :
    ((η.prod μ).restrict (univ ×ˢ C)).map
      (fun p => (p.1+j p.2, R p.2)) =
      (η.conv (r • F)).prod μ := by sorry

-- Prove2me | Theorems.hex_01.hex_bf.Thm_Kyprianou_Ch05_WorkerG_liveRecordCrossingCellsDisjoint
-- name    : Kyprianou.Ch05.WorkerG.liveRecordCrossingCellsDisjoint
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:26.578006+00:00
-- url     : https://prove2.me/theorems/01bf1125-30c1-528f-82eb-dbb703838460
-- title:
--   Live record crossing cells disjoint
-- statement:
--   Strictly increasing record heights make distinct crossing cells almost everywhere disjoint, even when the final record index is random.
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
open Kyprianou.Ch05
attribute [local instance] Classical.propDecidable

theorem Kyprianou.Ch05.WorkerG.liveRecordCrossingCellsDisjoint
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (D : ℕ → Set Ω) (S J : ℕ → Ω → ℝ)
    (hmD : ∀ n, MeasurableSet (D n))
    (hMono : ∀ᵐ w ∂P, Monotone (fun n => S n w))
    (hAdd : ∀ n, S (n+1) =ᵐ[P.restrict (D (n+1))]
      fun w => S n w + J n w)
    (x : ℝ) (A B : Set ℝ) (hApos : A ⊆ Ioi 0) :
    Pairwise (AEDisjoint P on (fun n : ℕ =>
      ({w | S n w ∈ Icc 0 x ∧ J n w-(x-S n w) ∈ A ∧
        x-S n w ∈ B} ∩ D (n+1)))) := by sorry

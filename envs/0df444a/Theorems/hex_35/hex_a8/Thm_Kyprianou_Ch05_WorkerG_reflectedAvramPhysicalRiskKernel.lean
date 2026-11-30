-- Prove2me | Theorems.hex_35.hex_a8.Thm_Kyprianou_Ch05_WorkerG_reflectedAvramPhysicalRiskKernel
-- name    : Kyprianou.Ch05.WorkerG.reflectedAvramPhysicalRiskKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:47.858202+00:00
-- url     : https://prove2.me/theorems/35a87ba0-0541-419b-8d15-4ec88fbfe087
-- title:
--   Reflected avram physical risk kernel
-- statement:
--   Correct physical joint passage law for a compatible spectrally negative model, with the first-record law supplied by Corollary 4.12.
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
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open MeasureTheory Set Function Filter ProbabilityTheory
open MeasureTheory Set Filter AvramDividend.Classical
open Kyprianou.Ch05
open MeasureTheory Set Filter ProbabilityTheory Function AvramDividend.Classical
open scoped NNReal ENNReal Topology
attribute [local instance] Classical.propDecidable

theorem Kyprianou.Ch05.WorkerG.reflectedAvramPhysicalRiskKernel
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration NNReal mΩ} (L : SpectrallyNegativeLevy P G)
    (hBV : L.BoundedVariation) (hd : 0 < L.drift)
    (hmean : 0 < derivWithin L.ψ (Ici 0) 0)
    (nu : Measure ℝ) (m : ℝ) (hm : 0 < m) (hnet : m < L.drift)
    (hnu : L.ν = nu.map (fun z => -z))
    (hfin : ∀ z > 0, nu (Ioi z) ≠ ⊤)
    (hM : m = ∫ z in Ioi (0 : ℝ), (nu (Ioi z)).toReal ∂volume)
    (x : ℝ) (hx : 0 < x) (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let Y : NNReal → Ω → ℝ := fun t w => -L.X t w
    let F := ascendingRecordJumpDistribution nu m
    let r := ENNReal.ofReal (m/L.drift)
    P {w | PassageFinite Y (fun _ => ⊤) x w ∧
      passageOvershoot Y (fun _ => ⊤) x w ∈ A ∧
      x - runningSupremumBefore Y (passageFiniteTime Y (fun _ => ⊤) x w) w ∈ B} =
    r * renewalJointKernel
      (Measure.sum (fun n : ℕ => r^n • renewalConvolutionPower F n)) F x A B := by sorry

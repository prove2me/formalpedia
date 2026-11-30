-- Prove2me | Theorems.hex_38.hex_0d.Thm_Kyprianou_Ch05_WorkerG_generalPhysicalRiskKernel
-- name    : Kyprianou.Ch05.WorkerG.generalPhysicalRiskKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:36.237046+00:00
-- url     : https://prove2.me/theorems/380dd83d-c30f-59aa-b27b-cca587cdd003
-- title:
--   General physical risk kernel
-- statement:
--   Transfer the defective joint law back from the completed reflected model.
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
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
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
open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open MeasureTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Topology AvramDividend.Classical
open Kyprianou.Ch05
attribute [local instance] Classical.propDecidable

theorem Kyprianou.Ch05.WorkerG.generalPhysicalRiskKernel
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : NNReal → Ω → ℝ) (hY : IsLevyProcess Y P)
    (T : LevyKhintchineTriple)
    (hLK : ∀ t ξ, charFun (P.map (Y t)) ξ =
      Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T ξ))
    (hBV : T.gaussianVariance = 0 ∧
      (∫⁻ z in Ioo (-1 : ℝ) 1, ENNReal.ofReal |z| ∂T.levyMeasure) < ⊤)
    (hpos : T.levyMeasure (Iio 0) = 0)
    (m : ℝ) (hm : 0 < m)
    (hM : m = ∫ z in Ioi (0 : ℝ), (T.levyMeasure (Ioi z)).toReal ∂volume)
    (d : ℝ) (hd : d = -(T.drift - ∫ z in Ioo (-1 : ℝ) 1, z ∂T.levyMeasure))
    (hnet : m < d)
    (x : ℝ) (hx : 0 < x) (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let F := ascendingRecordJumpDistribution T.levyMeasure m
    let r := ENNReal.ofReal (m/d)
    P {w | PassageFinite Y (fun _ => ⊤) x w ∧
      passageOvershoot Y (fun _ => ⊤) x w ∈ A ∧
      x - runningSupremumBefore Y (passageFiniteTime Y (fun _ => ⊤) x w) w ∈ B} =
    r * renewalJointKernel
      (Measure.sum (fun n : ℕ => r^n • renewalConvolutionPower F n)) F x A B := by sorry

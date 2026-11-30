-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.negateLeanLevyProcess
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:49:53.821053+00:00
-- url     : https://prove2.me/submissions/517e42ae-5205-4fc6-8bee-b20a8c34c220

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
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration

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
open Kyprianou.Ch05

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : NNReal → Ω → ℝ) (hY : IsLevyProcess Y P) :
    IsLevyProcess (fun t w => -Y t w) P := by
  refine ⟨?_,?_,?_,?_⟩
  · funext w
    simp [congrFun hY.start_zero w]
  · intro n t ht
    have h := (hY.indep_increments n t ht).comp
      (fun _ (z : ℝ) => -z) (fun _ => measurable_neg)
    convert h using 1
    funext i w
    simp [increment,sub_eq_add_neg,add_comm]
  · intro s h
    have H := (hY.stationary_increments s h).comp (measurable_neg : Measurable (fun z : ℝ => -z))
    convert H using 1 <;> funext w <;> simp [increment,sub_eq_add_neg,add_comm]
  · filter_upwards [hY.cadlag_ae] with w hw
    intro t
    obtain ⟨hr,l,hl⟩ := hw t
    exact ⟨hr.neg,-l,hl.neg⟩

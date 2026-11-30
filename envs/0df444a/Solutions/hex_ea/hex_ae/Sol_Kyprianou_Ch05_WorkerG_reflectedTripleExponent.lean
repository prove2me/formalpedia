-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.reflectedTripleExponent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T16:01:40.361061+00:00
-- url     : https://prove2.me/submissions/8fb5ac20-3627-45c8-aeb7-3f6cf191c4a0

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
import Theorems.hex_54.hex_50.Thm_ProbabilityTheory_measurable_levyCompensatedIntegrand
import Theorems.hex_e4.hex_70.Thm_Kyprianou_Ch05_WorkerG_reflectLevyMeasure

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
    (T : LevyKhintchineTriple) (ξ : ℝ) :
    let U : LevyKhintchineTriple :=
      ⟨-T.drift,T.gaussianVariance,T.levyMeasure.map (fun z => -z),
        Kyprianou.Ch05.WorkerG.reflectLevyMeasure T.levyMeasure T.levyMeasure_isLevyMeasure⟩
    Kyprianou.Ch01.levyTripleExponent U ξ =
      Kyprianou.Ch01.levyTripleExponent T (-ξ) := by
  intro U
  have hn : Measurable (fun z : ℝ => -z) := measurable_neg
  have hi : (∫ x, levyCompensatedIntegrand ξ x ∂U.levyMeasure) =
      ∫ x, levyCompensatedIntegrand (-ξ) x ∂T.levyMeasure := by
    change (∫ x, levyCompensatedIntegrand ξ x ∂T.levyMeasure.map (fun z => -z)) = _
    rw [integral_map hn.aemeasurable
      (ProbabilityTheory.measurable_levyCompensatedIntegrand ξ).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with z
    unfold levyCompensatedIntegrand
    simp [abs_neg]
  unfold Kyprianou.Ch01.levyTripleExponent
  rw [hi]
  dsimp [U]
  push_cast
  ring

-- Prove2me | Theorems.hex_46.hex_f8.Thm_continuousAdmissibleMaximumClocksDifferentFiltrationsProportionalV1
-- name    : continuousAdmissibleMaximumClocksDifferentFiltrationsProportionalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:55:25.011978+00:00
-- url     : https://prove2.me/theorems/46f8756c-0559-5591-b86f-180bd590cb9c
-- title:
--   Continuous admissible maximum clocks are proportional across filtrations
-- statement:
--   Any two continuous zero-start admissible local-time clocks at the maximum of the same real Lévy process are almost surely related at all times by one positive deterministic scale, even when the two clock filtrations are different.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.7

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.NNReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightLim
import Theorems.hex_36.hex_3e.Thm_Kyprianou_Ch06_WorkerC_boundedLadderPathCadlag
import Theorems.hex_f1.hex_f7.Thm_Kyprianou_Ch06_WorkerC_conditionedKilledIncrementRegeneration
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_3d.hex_c7.Thm_Kyprianou_Ch06_WorkerC_continuousInverseSequenceRegenerationWithoutCompleteness
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_8b.hex_8b.Thm_bivariateLaplaceSubprobabilitySemigroupExponentV1
import Theorems.hex_8b.hex_e0.Thm_killedRegenerativeKernelConvolutionV1
import Theorems.hex_da.hex_cb.Thm_survivingBivariateLawKernelAnalyticInputsV1
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped Topology NNReal Interval ENNReal BigOperators
set_option autoImplicit false

theorem continuousAdmissibleMaximumClocksDifferentFiltrationsProportionalV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ) (L M : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hM : IsAdmissibleLocalTimeAtMaximum P G X M)
    (hCL : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (hCM : ∀ᵐ w ∂P, Continuous (fun t => M t w) ∧ M 0 w = 0) :
    ∃ c : NNReal, 0 < c ∧ ∀ᵐ w ∂P, ∀ t, M t w = c * L t w := by sorry

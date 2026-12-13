-- Prove2me | solution 2 for e7_rectangle_event_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:28:48.136338+00:00
-- url     : https://prove2.me/submissions/b0d2dae8-667d-44c5-9d2f-9466c9690e5f

import Definitions.hex_b6.hex_dc.Def_auto_M04_6e37b463_SolvesMartingaleProblem
import Definitions.hex_2f.hex_a1.Def_auto_M04_6e37b463_UniformBoundedFunction
import Definitions.hex_10.hex_a5.Def_auto_M04_6e37b463_processPast
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Definitions.hex_4d.hex_35.Def_e7_rectangle_event
open MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology
open EthierKurtz Classical
theorem solution
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → E) (hXmeas : Measurable (Function.uncurry X))
    (n : ℕ) (r : Fin n → ℝ≥0) (B : Fin n → Set E)
    (hB : ∀ i, MeasurableSet (B i)) :
    MeasurableSet (e7_rectangle_event X n r B) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold e7_rectangle_event; first | fun_prop | continuity | measurability | simp_all | aesop)

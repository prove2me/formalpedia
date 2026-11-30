-- Prove2me | Theorems.hex_23.hex_10.Thm_e7_empty_past_initial_L_integrals_eq
-- name    : e7_empty_past_initial_L_integrals_eq
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-06T06:25:07.073502+00:00
-- url     : https://prove2.me/theorems/2310dfa6-1e75-49d6-8324-335879e11ab0
-- title:
--   e7_empty_past_initial_L_integrals_eq
-- statement:
--   Automatically extracted helper theorem e7_empty_past_initial_L_integrals_eq from oversized parent candidate 36dfbb02f7259909607e9c7b2ea61d13c82bc7906f739bb3c20fee07b43f20d8.
-- source:
--   candidate-decomposition:e7f29b55-7342-4ff0-afdb-be23ceaf9cb9:36dfbb02f7259909607e9c7b2ea61d13c82bc7906f739bb3c20fee07b43f20d8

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
open MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology
open EthierKurtz Classical

theorem e7_empty_past_initial_L_integrals_eq
    {E Ω Ω' : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    [MeasurableSpace Ω']
    (A : Submodule ℝ (UniformBoundedFunction E × UniformBoundedFunction E))
    (μ : Measure E) (P : Measure Ω) (Q : Measure Ω')
    (X : ℝ≥0 → Ω → E) (Y : ℝ≥0 → Ω' → E)
    (hX : SolvesMartingaleProblem A μ P X)
    (hY : SolvesMartingaleProblem A μ Q Y)
    (f : UniformBoundedFunction E) :
    (∫ x, (f : E → ℝ) x ∂Measure.map (fun ω => X 0 ω) P) =
      ∫ x, (f : E → ℝ) x ∂Measure.map (fun ω => Y 0 ω) Q := by sorry

-- Prove2me | Theorems.hex_22.hex_05.Thm_canonicalIndependentLifetimeSelectedMarkCountMeanV1
-- name    : canonicalIndependentLifetimeSelectedMarkCountMeanV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:57:44.459198+00:00
-- url     : https://prove2.me/theorems/22055578-0d30-5934-a748-cc4c7ca5d061
-- title:
--   Canonical Poisson mark count before an independent lifetime
-- statement:
--   For a canonical Poisson family, count the selected marked atoms with time in (0,h] that occur strictly before an independent lifetime of exponential tail. Its extended expectation is the integrated survival probability over (0,h] multiplied by the intensity of the selected mark set. Infinite expectations are allowed.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Theorems.hex_ea.hex_a9.Thm_Kyprianou_Ch05_pointFamilyNonnegativeTimeKLSBridgeV1GenericV1
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology
open Classical
set_option autoImplicit false

theorem canonicalIndependentLifetimeSelectedMarkCountMeanV1
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Nonempty E]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (nu : Measure E) [SigmaFinite nu]
    (K : ℕ → Ω → ℕ) (Z : ℕ → ℕ → Ω → ℝ × E)
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod nu) Q)
    (mu : Measure (WithTop NNReal)) [IsProbabilityMeasure mu]
    (B : Set E) (hB : MeasurableSet B) (h : NNReal) (eta : ℝ)
    (hLife : ∀ s : NNReal,
      mu (Ioi (s:WithTop NNReal)) = ENNReal.ofReal (Real.exp (-eta*(s:ℝ)))) :
    (∫⁻ z : Ω × WithTop NNReal, ∑' i : ℕ × ℕ,
      if i.2 < K i.1 z.1 ∧ (Z i.1 i.2 z.1).1 ∈ Ioc 0 (h:ℝ) ∧
        (Z i.1 i.2 z.1).2 ∈ B ∧
        ((Z i.1 i.2 z.1).1.toNNReal:WithTop NNReal) < z.2
      then (1:ENNReal) else 0 ∂(Q.prod mu)) =
      (∫⁻ s : ℝ in Ioc (0:ℝ) (h:ℝ), ENNReal.ofReal (Real.exp (-eta*s)) ∂volume) *
        nu B := by sorry

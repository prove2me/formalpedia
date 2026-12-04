-- Prove2me | Theorems.hex_05.hex_3c.Thm_syntheticKilledHeightPotentialFamilyForTripletV1
-- name    : syntheticKilledHeightPotentialFamilyForTripletV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:50:09.911604+00:00
-- url     : https://prove2.me/theorems/053caa04-da82-54c6-abea-f5d192e7319c
-- title:
--   A killed subordinator and its potential for any given height triplet
-- statement:
--   Every killed Laplace triplet on the positive half-line is realized by a probability space with an ascending subordinator, its independent lifetime, its potential measures, and its prescribed marginal Laplace transforms, including when the killing rate is zero.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.8: clock-height comparison

import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem syntheticKilledHeightPotentialFamilyForTripletV1
    (eta d : ℝ) (ν : Measure ℝ) (φ : ℝ → ℝ)
    (hT : Kyprianou.Ch05.IsKilledLaplaceTriplet eta d ν φ) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
      ∃ (P : Measure Ω) (hp : IsProbabilityMeasure P), letI : IsProbabilityMeasure P := hp
        ∃ (Y : NNReal → Ω → ℝ) (D : Ω → WithTop NNReal) (U : ℝ → Measure ℝ),
          Kyprianou.Ch05.IsKilledSubordinator P Y D eta ∧
          Kyprianou.Ch05.IsKilledPotentialFamily P Y D U ∧
          (∀ (t : NNReal) (β : ℝ), 0 ≤ β →
            (∫ w, Real.exp (-β * Y t w) ∂P) = Real.exp (-(t : ℝ)*(φ β-eta))) := by sorry

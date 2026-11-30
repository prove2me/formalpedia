-- Prove2me | Theorems.hex_06.hex_83.Thm_Kyprianou_Ch05_bivariateOccupationHorizonV1
-- name    : Kyprianou.Ch05.bivariateOccupationHorizonV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:29:28.560751+00:00
-- url     : https://prove2.me/theorems/0683eef0-c2eb-4aac-8852-71866781d4fd
-- title:
--   bivariateOccupationHorizonV1
-- statement:
--   The discounted crossing kernel obeys generic horizon exhaustion.
-- source:
--   Kyprianou (2006), Chapter 5, Exercises 5.2 and 5.4

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.bivariateOccupationHorizonV1
    {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (Pi : Measure (ℝ × ℝ)) [SigmaFinite Pi] (V X : NNReal → Ω → ℝ × ℝ)
    (hV : Measurable (Function.uncurry V)) (hX : ∀ t, Measurable (X t))
    (he : ∀ t : NNReal, 0 < t → V t =ᵐ[Q] X t) (η x : ℝ)
    (T S B A : Set ℝ) (hT : MeasurableSet T) (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hA : MeasurableSet A) :
    let k := fun p : ℝ × ℝ => ∫⁻ z : ℝ × ℝ,
      if z.1 ∈ T ∧ p.1 ∈ S ∧ x-p.2 ∈ B ∧ p.2+z.2-x ∈ A ∧
        p.2 ≤ x ∧ x < p.2+z.2 then (1 : ENNReal) else 0 ∂Pi
    Tendsto (fun n : ℕ => ∫⁻ w, ∫⁻ t in Icc (0 : ℝ) (n : ℝ),
      if 0 < t then ENNReal.ofReal (Real.exp (-η*t))*k (V t.toNNReal w) else 0
        ∂volume ∂Q) atTop
      (nhds (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-η*t))*
        (∫⁻ p,k p ∂(Q.map (X t.toNNReal))) ∂volume)) := by sorry

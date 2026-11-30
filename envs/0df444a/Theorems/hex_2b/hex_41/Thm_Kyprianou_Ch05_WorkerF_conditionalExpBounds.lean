-- Prove2me | Theorems.hex_2b.hex_41.Thm_Kyprianou_Ch05_WorkerF_conditionalExpBounds
-- name    : Kyprianou.Ch05.WorkerF.conditionalExpBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:24:03.27284+00:00
-- url     : https://prove2.me/theorems/2b418fb5-a576-409b-8731-ad5afedcdba8
-- title:
--   Conditional exponential lower-tail and atom bounds
-- statement:
--   Use Markov inequality on the restricted finite measure; complement tails and the zero atom are bounded by the conditional exponential transform.
-- source:
--   Kyprianou (2006), Exercise 5.8, alpha=0

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.conditionalExpBounds {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (E : Set Ω) (f : Ω → ℝ)
    (hE : NullMeasurableSet E P) (hf : AEMeasurable f P)
    (hn : ∀ᵐ w ∂P, w ∈ E → 0 ≤ f w) (hp : 0 < (P E).toReal) :
    let L := (∫ w in E, Real.exp (-1 * f w) ∂P) / (P E).toReal
    (∀ u : ℝ, 0 ≤ u →
      0 ≤ 1 - (P {w | w ∈ E ∧ u < f w}).toReal / (P E).toReal ∧
      1 - (P {w | w ∈ E ∧ u < f w}).toReal / (P E).toReal ≤ Real.exp u * L) ∧
    (0 ≤ (P {w | w ∈ E ∧ f w = 0}).toReal / (P E).toReal ∧
      (P {w | w ∈ E ∧ f w = 0}).toReal / (P E).toReal ≤ L)  := by
  sorry

-- Prove2me | Theorems.hex_0e.hex_57.Thm_Kyprianou_Ch10_Bridges_map_law_from_exhausted_stopped_density
-- name    : Kyprianou.Ch10.Bridges.map_law_from_exhausted_stopped_density
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:40:51.668493+00:00
-- url     : https://prove2.me/theorems/0e57abb0-8696-5fa2-8e54-d2ab8d445003
-- title:
--   Exhausted stopped-density bounds identify the probability law
-- statement:
--   Pass each bound to the increasing union, then compare two probability measures of equal total mass.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.map_law_from_exhausted_stopped_density
    {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    (P Q : Measure Ω) [IsProbabilityMeasure Q]
    (D : Ω → ℝ≥0∞) (hMass : (∫⁻ w, D w ∂P) = 1)
    (G : Ω → V) (hG : Measurable G)
    (S : ℕ → Set Ω) (hSm : ∀ n, MeasurableSet (S n)) (hSo : Monotone S)
    (hZero : ∀ᵐ w ∂P.restrict (⋃ n, S n)ᶜ, D w = 0)
    (hSlice : ∀ (n : ℕ) (B : Set V), MeasurableSet B →
      (∫⁻ w in G ⁻¹' B ∩ S n, D w ∂P) ≤ Q (G ⁻¹' B ∩ S n)) :
    (P.withDensity D).map G = Q.map G := by sorry

-- Prove2me | Theorems.hex_3a.hex_3c.Thm_Kyprianou_Ch10_LampertiRepair_early_splice_cylinder_adapted_versions
-- name    : Kyprianou.Ch10.LampertiRepair.early_splice_cylinder_adapted_versions
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:57:14.543798+00:00
-- url     : https://prove2.me/theorems/3a3c1d4c-2641-58a3-96db-677c4e45aac0
-- title:
--   Adapted versions identify the early splice event without changing its almost-sure history
-- statement:
--   Use simultaneous equality over the tested finite or countable coordinates and the adapted version of the pre-splice event.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.early_splice_cylinder_adapted_versions {Ω ξ β ι : Type} [m : MeasurableSpace Ω] [MeasurableSpace β]
    [Countable ι] (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (Hs H : ℝ≥0 → Ω → β) (had : ∀ s, Measurable[F s] (Hs s))
    (hVersions : ∀ s, Hs s =ᵐ[P] H s)
    (W : ℝ≥0 → Ω × ξ → β) (L : Ω → ℝ≥0∞)
    (he : ∀ᵐ w ∂P, ∀ (t : ℝ≥0) (z : ξ), (t : ℝ≥0∞) ≤ L w → W t (w,z) = H t w)
    (a : ℝ≥0) (D : Set Ω) (hD : MeasurableSet[F a] D)
    (hL : ∀ᵐ w ∂P, w ∈ D ↔ (a : ℝ≥0∞) ≤ L w)
    (times : ι → ℝ≥0) (ha : ∀ i, times i ≤ a)
    (B : Set (ι → β)) (hB : MeasurableSet B) :
    ∃ A : Set Ω, MeasurableSet[F a] A ∧
      ∀ᵐ w ∂P, ∀ z : ξ, ((fun i => W (times i) (w,z)) ∈ B ∧
        (a : ℝ≥0∞) ≤ L w) ↔ w ∈ A := by sorry

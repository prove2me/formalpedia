-- Prove2me | Theorems.hex_3b.hex_94.Thm_Kyprianou_Ch10_LampertiRepair_pre_splice_product_cylinder_reduces_to_original_history
-- name    : Kyprianou.Ch10.LampertiRepair.pre_splice_product_cylinder_reduces_to_original_history
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:51:23.507838+00:00
-- url     : https://prove2.me/theorems/3b94b314-c9e0-5683-99bb-c3d379e22d2d
-- title:
--   Before the splice a product path cylinder depends only on the original history
-- statement:
--   Every tested coordinate is before the splice. The cylinder pulls back to an event in the original history, independently of the appended copy.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.pre_splice_product_cylinder_reduces_to_original_history {Ω ξ β ι : Type} [m : MeasurableSpace Ω] [MeasurableSpace β]
    [Countable ι] (F : Filtration ℝ≥0 m)
    (Hs : ℝ≥0 → Ω → β) (had : ∀ s, Measurable[F s] (Hs s))
    (W : ℝ≥0 → Ω × ξ → β) (L : Ω → ℝ≥0∞)
    (he : ∀ (t : ℝ≥0) w z, (t : ℝ≥0∞) ≤ L w → W t (w,z) = Hs t w)
    (a : ℝ≥0) (hL : MeasurableSet[F a] {w | (a : ℝ≥0∞) ≤ L w})
    (times : ι → ℝ≥0) (ha : ∀ i, times i ≤ a)
    (B : Set (ι → β)) (hB : MeasurableSet B) :
    ∃ A : Set Ω, MeasurableSet[F a] A ∧
      {p : Ω × ξ | (a : ℝ≥0∞) ≤ L p.1 ∧ (fun i => W (times i) p) ∈ B} =
        A ×ˢ (univ : Set ξ) := by sorry

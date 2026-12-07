-- Prove2me | Theorems.hex_03.hex_66.Thm_Kyprianou_Ch10_LampertiRepair_post_splice_product_cylinder_section_is_in_elapsed_history
-- name    : Kyprianou.Ch10.LampertiRepair.post_splice_product_cylinder_section_is_in_elapsed_history
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:51:57.09007+00:00
-- url     : https://prove2.me/theorems/0366297f-e6f9-56bf-bcc6-711fa492acd8
-- title:
--   After the splice a product path cylinder section belongs to the elapsed future history
-- statement:
--   Fix the original path. Earlier coordinates are either fixed original observations or future-copy observations no later than the elapsed cutoff.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.post_splice_product_cylinder_section_is_in_elapsed_history {Ω ξ β ι : Type} [m : MeasurableSpace ξ] [MeasurableSpace β]
    [Countable ι] (F : Filtration ℝ≥0 m)
    (Hs : ℝ≥0 → Ω → β) (D : ℝ≥0 → ξ → β) (had : ∀ s, Measurable[F s] (D s))
    (W : ℝ≥0 → Ω × ξ → β) (L : Ω → ℝ≥0∞)
    (he : ∀ t w z, W t (w,z) = if (L w) < (t : ℝ≥0∞)
      then D (t - (L w).toNNReal) z else Hs t w)
    (w : Ω) (a : ℝ≥0)
    (times : ι → ℝ≥0) (ha : ∀ i, times i ≤ a)
    (B : Set (ι → β)) (hB : MeasurableSet B) :
    MeasurableSet[F (a - (L w).toNNReal)] {z : ξ | (fun i => W (times i) (w,z)) ∈ B} := by sorry

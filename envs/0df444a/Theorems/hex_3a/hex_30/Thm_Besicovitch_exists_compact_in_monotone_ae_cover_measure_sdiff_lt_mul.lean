-- Prove2me | Theorems.hex_3a.hex_30.Thm_Besicovitch_exists_compact_in_monotone_ae_cover_measure_sdiff_lt_mul
-- name    : Besicovitch.exists_compact_in_monotone_ae_cover_measure_sdiff_lt_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:10:56.873978+00:00
-- url     : https://prove2.me/theorems/3a30d8cf-1415-5a38-b228-41f0e86288b5
-- title:
--   Besicovitch: exists compact in monotone ae cover measure sdiff lt mul
-- statement:
--   The compact core can be chosen so that the discarded mass is a prescribed positive fraction
--   of the retained mass.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/CompactExhaustion.lean#L91-L132
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/CompactExhaustion.lean#L91-L132

module
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_37.hex_f3.Def_Besicovitch_Measure_CompactExhaustion
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
open Besicovitch
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [T2Space X]

theorem Besicovitch.exists_compact_in_monotone_ae_cover_measure_sdiff_lt_mul {mu : Measure X}
    [Measure.InnerRegularCompactLTTop mu] {A : Set X} (hA : MeasurableSet A)
    (hA_pos : 0 < mu A) (hA_finite : mu A ≠ ∞) {G : ℕ → Set X}
    (hG_measurable : ∀ n, MeasurableSet (G n)) (hG_subset : ∀ n, G n ⊆ A)
    (hG_mono : Monotone G) (hcovered : ∀ᵐ x ∂mu.restrict A, x ∈ ⋃ n, G n)
    {coefficient : ℝ≥0∞} (hcoefficient_pos : 0 < coefficient)
    (hcoefficient_finite : coefficient ≠ ∞) :
    ∃ (n : ℕ) (F : Set X), IsCompact F ∧ F ⊆ G n ∧
      mu (A \ F) < coefficient * mu F := by sorry

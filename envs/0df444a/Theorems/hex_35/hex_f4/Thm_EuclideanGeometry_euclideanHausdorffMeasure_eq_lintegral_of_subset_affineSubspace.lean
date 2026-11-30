-- Prove2me | Theorems.hex_35.hex_f4.Thm_EuclideanGeometry_euclideanHausdorffMeasure_eq_lintegral_of_subset_affineSubspace
-- name    : EuclideanGeometry.euclideanHausdorffMeasure_eq_lintegral_of_subset_affineSubspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:09:44.500749+00:00
-- url     : https://prove2.me/theorems/35f4521b-9518-557c-91f7-8d4c7b527718
-- title:
--   Euclidean Geometry: euclidean Hausdorff Measure eq lintegral of subset affine Subspace
-- statement:
--   Hausdorff measure of a measurable set contained in an affine subspace, expressed as the
--   integral of its perpendicular cross-sections along a line in that subspace.
--
--   This proof is adapted from `EuclideanGeometry.euclideanHausdorffMeasure_eq_lintegral'` in
--   mathlib PR #37910.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/EuclideanCrossSection.lean#L45-L104
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/EuclideanCrossSection.lean#L45-L104

module
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Definitions.hex_60.hex_77.Def_StdSimplexMeasure_EuclideanCrossSection
set_option autoImplicit true
@[expose] public section
open MeasureTheory Measure Module Submodule AffineSubspace
open scoped ENNReal NNReal
public section
noncomputable section
open EuclideanGeometry
variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [MeasurableSpace V] [BorelSpace V]
variable [MetricSpace P] [NormedAddTorsor V P] [MeasurableSpace P] [BorelSpace P]

theorem EuclideanGeometry.euclideanHausdorffMeasure_eq_lintegral_of_subset_affineSubspace
    (p : P) {v : V} (hv : v ≠ 0) {t : Set P} (ht : MeasurableSet t)
    {s : AffineSubspace ℝ P} (hvs : v ∈ s.direction) (hts : t ⊆ s)
    [FiniteDimensional ℝ s.direction] :
    μHE[finrank ℝ s.direction] t = ‖v‖ₑ * ∫⁻ (x : ℝ),
      μHE[finrank ℝ s.direction - 1]
        (t ∩ AffineSubspace.mk' (x • v +ᵥ p) (ℝ ∙ v)ᗮ) := by sorry

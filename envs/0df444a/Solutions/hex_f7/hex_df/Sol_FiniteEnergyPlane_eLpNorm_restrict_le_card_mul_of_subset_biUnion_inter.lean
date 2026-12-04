-- Prove2me | solution 1 for FiniteEnergyPlane.eLpNorm_restrict_le_card_mul_of_subset_biUnion_inter
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T11:52:08.170885+00:00
-- url     : https://prove2.me/submissions/ec611711-a2dc-4884-a1e5-2f46faddb6ec

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_97.hex_80.Thm_JHolomorphic_eLpNorm_restrict_le_of_subset_biUnion
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem eLpNorm_restrict_le_add_of_subset_union_aux {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] (μ : Measure α) {f : α → F} (hf : AEStronglyMeasurable f μ)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {R K₁ K₂ : Set α} (hR : MeasurableSet R) (h₁ : MeasurableSet K₁)
    (h₂ : MeasurableSet K₂) (hsub : R ⊆ K₁ ∪ K₂) :
    eLpNorm f q (μ.restrict R) ≤ eLpNorm f q (μ.restrict K₁) + eLpNorm f q (μ.restrict K₂) := by
  have hgm1 : AEStronglyMeasurable (fun z => ‖K₁.indicator f z‖) μ := (hf.indicator h₁).norm
  have hgm2 : AEStronglyMeasurable (fun z => ‖K₂.indicator f z‖) μ := (hf.indicator h₂).norm
  calc eLpNorm f q (μ.restrict R) = eLpNorm (R.indicator f) q μ :=
        (eLpNorm_indicator_eq_eLpNorm_restrict hR).symm
    _ ≤ eLpNorm ((fun z => ‖K₁.indicator f z‖) + fun z => ‖K₂.indicator f z‖) q μ := by
        refine eLpNorm_mono fun z => ?_
        rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        by_cases hz : z ∈ R
        · rw [indicator_of_mem hz]
          rcases hsub hz with hz1 | hz2
          · rw [indicator_of_mem hz1]; exact le_add_of_nonneg_right (norm_nonneg _)
          · rw [indicator_of_mem hz2]; exact le_add_of_nonneg_left (norm_nonneg _)
        · rw [indicator_of_notMem hz, norm_zero]; positivity
    _ ≤ eLpNorm (fun z => ‖K₁.indicator f z‖) q μ +
          eLpNorm (fun z => ‖K₂.indicator f z‖) q μ := eLpNorm_add_le hgm1 hgm2 hq
    _ = _ := by
        rw [eLpNorm_norm, eLpNorm_norm, eLpNorm_indicator_eq_eLpNorm_restrict h₁,
          eLpNorm_indicator_eq_eLpNorm_restrict h₂]

theorem eLpNorm_restrict_le_card_mul_of_subset_biUnion_inter_aux {F : Type*}
    [NormedAddCommGroup F] {f : ℂ → F} (hf : AEStronglyMeasurable f volume) {q : ℝ≥0∞}
    (hq : 1 ≤ q) (H S : Set ℂ) (hH : MeasurableSet H) (hS : MeasurableSet S) (hSH : S ⊆ H)
    (t : Finset ℂ) (s : ℝ) (hcov : S ⊆ ⋃ x ∈ t, ball x s) (C : ℝ≥0∞)
    (h : ∀ x ∈ t, eLpNorm f q (volume.restrict (ball x s ∩ H)) ≤ C) :
    eLpNorm f q (volume.restrict S) ≤ t.card * C := by
  have h1 := JHolomorphic.eLpNorm_restrict_le_of_subset_biUnion (hf.indicator hH) hq S hS
    t s hcov C (fun x hx => by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hH, Measure.restrict_restrict hH, inter_comm]
      exact h x hx)
  have he : eLpNorm (H.indicator f) q (volume.restrict S) = eLpNorm f q (volume.restrict S) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem hS] with z hz
    exact indicator_of_mem (hSH hz) f
  rw [← he]; exact h1

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem solution {F : Type*}
    [NormedAddCommGroup F] {f : ℂ → F} (hf : AEStronglyMeasurable f volume) {q : ℝ≥0∞}
    (hq : 1 ≤ q) (H S : Set ℂ) (hH : MeasurableSet H) (hS : MeasurableSet S) (hSH : S ⊆ H)
    (t : Finset ℂ) (s : ℝ) (hcov : S ⊆ ⋃ x ∈ t, ball x s) (C : ℝ≥0∞)
    (h : ∀ x ∈ t, eLpNorm f q (volume.restrict (ball x s ∩ H)) ≤ C) :
    eLpNorm f q (volume.restrict S) ≤ t.card * C :=
  eLpNorm_restrict_le_card_mul_of_subset_biUnion_inter_aux hf hq H S hH hS hSH t s hcov C h

-- Prove2me | solution 1 for MeasureTheory.setIntegral_prod_Icc_slice
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:22.760597+00:00
-- url     : https://prove2.me/submissions/b257ccad-2639-4bfc-86ad-021f0f60e6c3

module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Theorems.hex_f0.hex_65.Thm_MeasureTheory_setIntegral_prod_slices
section
open MeasureTheory Set
public section
noncomputable section
namespace MeasureTheory
variable {α : Type*} [MeasurableSpace α]
omit [MeasurableSpace α] in
private theorem prod_Icc_slice_preimage (s : Set α) (lo hi : α → ℝ) (x : α) :
    Prod.mk x ⁻¹' {p : α × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc (lo p.1) (hi p.1)} =
      {t | x ∈ s ∧ t ∈ Icc (lo x) (hi x)} := by
  ext t
  simp [mem_Icc]
end MeasureTheory
end
end
end

set_option autoImplicit true
@[expose] public section
open MeasureTheory Set
public section
noncomputable section
open MeasureTheory
variable {α : Type*} [MeasurableSpace α]
namespace MeasureTheory
theorem _root_.solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} [SigmaFinite μ]
    {s : Set α} (hs : MeasurableSet s)
    {lo hi : α → ℝ} (hlo : Measurable lo) (hhi : Measurable hi)
    (f : α × ℝ → E)
    (hf : IntegrableOn f {p | p.1 ∈ s ∧ p.2 ∈ Icc (lo p.1) (hi p.1)} (μ.prod volume)) :
    ∫ p in {p | p.1 ∈ s ∧ p.2 ∈ Icc (lo p.1) (hi p.1)}, f p ∂μ.prod volume =
      ∫ x in s, ∫ t in Icc (lo x) (hi x), f (x, t) ∂volume ∂μ := by
  have hT := measurableSet_region_between_cc hlo hhi hs
  rw [setIntegral_prod_slices _ hT f hf, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with x
  rw [prod_Icc_slice_preimage]
  by_cases hx : x ∈ s
  · simp [hx, Icc]
  · simp [hx]
end MeasureTheory

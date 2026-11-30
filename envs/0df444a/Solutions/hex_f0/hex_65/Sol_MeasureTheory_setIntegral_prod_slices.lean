-- Prove2me | solution 1 for MeasureTheory.setIntegral_prod_slices
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:26.194872+00:00
-- url     : https://prove2.me/submissions/334733f0-6d51-4569-bc3f-e62e9204334f

module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices

set_option autoImplicit true
@[expose] public section
open MeasureTheory Set
public section
noncomputable section
open MeasureTheory
namespace MeasureTheory
theorem _root_.solution
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    (T : Set (α × β)) (hT : MeasurableSet T)
    (f : α × β → E) (hf : IntegrableOn f T (μ.prod ν)) :
    ∫ p in T, f p ∂μ.prod ν =
      ∫ x, ∫ y in Prod.mk x ⁻¹' T, f (x, y) ∂ν ∂μ := by
  rw [← integral_indicator hT]
  rw [integral_prod _ (hf.integrable_indicator hT)]
  apply integral_congr_ae
  filter_upwards with x
  change ∫ y, T.indicator f (x, y) ∂ν = ∫ y in Prod.mk x ⁻¹' T, f (x, y) ∂ν
  rw [← integral_indicator (measurable_prodMk_left hT)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl)
end MeasureTheory

-- Prove2me | solution 1 for MeasureTheory.setIntegral_prod_slices_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:21:54.484991+00:00
-- url     : https://prove2.me/submissions/1e7a8c4b-c12d-462f-ba19-72e8c88b8573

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
private theorem indicator_swap {α β γ : Type*} [Zero γ] (T : Set (α × β)) (f : α × β → γ) :
    (fun q : β × α ↦ T.indicator f q.swap) =
      (Prod.swap ⁻¹' T).indicator (fun q ↦ f q.swap) := by
  classical
  ext q
  rw [Set.indicator_apply, Set.indicator_apply]
  exact if_congr Set.mem_preimage.symm rfl rfl
variable {α : Type*} [MeasurableSpace α]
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
namespace MeasureTheory
theorem _root_.solution
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    (T : Set (α × β)) (hT : MeasurableSet T)
    (f : α × β → E) (hf : IntegrableOn f T (μ.prod ν)) :
    ∫ p in T, f p ∂μ.prod ν =
      ∫ y, ∫ x in Prod.mk y ⁻¹' (Prod.swap ⁻¹' T), f (x, y) ∂μ ∂ν := by
  have hS : MeasurableSet (Prod.swap ⁻¹' T) := hT.preimage measurable_swap
  have hf' : IntegrableOn (fun q : β × α ↦ f q.swap) (Prod.swap ⁻¹' T) (ν.prod μ) := by
    have hInt : Integrable ((Prod.swap ⁻¹' T).indicator (fun q ↦ f q.swap)) (ν.prod μ) := by
      rw [← indicator_swap T f]
      exact integrable_swap_iff.mpr (hf.integrable_indicator hT)
    exact (integrable_indicator_iff hS).mp hInt
  rw [← integral_indicator hT, ← integral_prod_swap, indicator_swap T f, integral_indicator hS]
  exact setIntegral_prod_slices (Prod.swap ⁻¹' T) hS (fun q ↦ f q.swap) hf'
end MeasureTheory

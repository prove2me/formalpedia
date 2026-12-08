-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.integrableProductOfSignedSections
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:27:38.568089+00:00
-- url     : https://prove2.me/submissions/55b5c685-9671-4733-8657-a858462df275

import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Filter
noncomputable section
set_option autoImplicit false

theorem solution {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (K : α × β → ℝ)
    (hM : AEStronglyMeasurable K (μ.prod ν))
    (hFib : ∀ᵐ z ∂ν, Integrable (fun x => K (x,z)) μ)
    (hSign : ∀ᵐ z ∂ν,
      (∀ᵐ x ∂μ, 0 ≤ K (x,z)) ∨ (∀ᵐ x ∂μ, K (x,z) ≤ 0))
    (hOut : Integrable (fun z => ∫ x, K (x,z) ∂μ) ν) :
    Integrable K (μ.prod ν) := by
  apply (integrable_prod_iff' hM).mpr
  refine ⟨hFib,?_⟩
  apply hOut.norm.congr
  filter_upwards [hSign] with z h
  rcases h with hp|hn
  · have H : (fun x => ‖K (x,z)‖) =ᵐ[μ] fun x => K (x,z) :=
      hp.mono fun _ hx => Real.norm_of_nonneg hx
    rw [integral_congr_ae H,Real.norm_of_nonneg (integral_nonneg_of_ae hp)]
  · have H : (fun x => ‖K (x,z)‖) =ᵐ[μ] fun x => -K (x,z) :=
      hn.mono fun _ hx => Real.norm_of_nonpos hx
    rw [integral_congr_ae H,integral_neg,Real.norm_of_nonpos (integral_nonpos_of_ae hn)]

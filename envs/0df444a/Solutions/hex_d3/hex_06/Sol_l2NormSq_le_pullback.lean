-- Prove2me | solution 1 for l2NormSq_le_pullback
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:19:30.164131+00:00
-- url     : https://prove2.me/submissions/86498a13-1862-40aa-8808-c7664b26e165

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_92.hex_18.Thm_lintegral_image_holomorphic

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex
theorem _root_.solution {Ω : Set ℂ} (hΩ : IsOpen Ω) {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ Ω) (hinj : InjOn Φ Ω) {M : ℝ}
    (hM : ∀ z ∈ Ω, ‖deriv Φ z‖ ^ 2 ≤ M) {u : ℂ → ℝ} (hu : tsupport u ⊆ Φ '' Ω) :
    l2NormSq u ≤ ENNReal.ofReal M * l2NormSq (Ω.indicator (fun z => u (Φ z))) := by
  unfold l2NormSq
  have hsupp : Function.support (fun w => ‖u w‖ₑ ^ 2) ⊆ Φ '' Ω := by
    intro w hw
    refine hu (subset_tsupport _ ?_)
    intro h; apply hw; simp [h]
  rw [← setLIntegral_eq_of_support_subset hsupp, lintegral_image_holomorphic hΩ hΦ hinj]
  calc ∫⁻ z in Ω, ENNReal.ofReal (‖deriv Φ z‖ ^ 2) * ‖u (Φ z)‖ₑ ^ 2
      ≤ ∫⁻ z in Ω, ENNReal.ofReal M * ‖Ω.indicator (fun z => u (Φ z)) z‖ₑ ^ 2 := by
        refine setLIntegral_mono' hΩ.measurableSet fun z hz => ?_
        rw [Set.indicator_of_mem hz]
        gcongr
        exact hM z hz
    _ = ENNReal.ofReal M * ∫⁻ z in Ω, ‖Ω.indicator (fun z => u (Φ z)) z‖ₑ ^ 2 :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self

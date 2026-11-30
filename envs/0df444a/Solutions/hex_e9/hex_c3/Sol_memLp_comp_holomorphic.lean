-- Prove2me | solution 1 for memLp_comp_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:10:41.744574+00:00
-- url     : https://prove2.me/submissions/3be460b7-87d8-4237-af12-377ccabc7a03

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_92.hex_18.Thm_lintegral_image_holomorphic


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {s : Set ℂ} (hs : IsOpen s) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G s) (hinj : InjOn G s) {c : ℝ} (hc : 0 < c)
    (hcG : ∀ η ∈ s, c ≤ ‖deriv G η‖) {u : ℂ → ℝ} (hum : StronglyMeasurable u)
    (hu : MemLp u 2 (volume.restrict (G '' s))) :
    MemLp (u ∘ G) 2 (volume.restrict s) := by
  have hGm : AEMeasurable G (volume.restrict s) :=
    hG.continuousOn.aemeasurable hs.measurableSet
  have hm : AEStronglyMeasurable (u ∘ G) (volume.restrict s) := hum.aestronglyMeasurable.comp_aemeasurable hGm
  refine (memLp_two_iff_integrable_sq hm).2 ⟨hm.pow 2, ?_⟩
  have hu2 := ((memLp_two_iff_integrable_sq hu.aestronglyMeasurable).1 hu).2
  unfold HasFiniteIntegral at hu2 ⊢
  have key := lintegral_image_holomorphic hs hG hinj (fun z => ‖u z ^ 2‖ₑ)
  set a := ENNReal.ofReal (c ^ 2)
  have ha0 : a ≠ 0 := by simp [a]; positivity
  have hle : ∫⁻ η in s, ‖(u ∘ G) η ^ 2‖ₑ ≤
      ∫⁻ η in s, a⁻¹ * (ENNReal.ofReal (‖deriv G η‖ ^ 2) * ‖u (G η) ^ 2‖ₑ) := by
    refine setLIntegral_mono' hs.measurableSet fun η hη => ?_
    have hab : a ≤ ENNReal.ofReal (‖deriv G η‖ ^ 2) :=
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hc.le (hcG η hη) 2)
    calc ‖(u ∘ G) η ^ 2‖ₑ = a⁻¹ * (a * ‖u (G η) ^ 2‖ₑ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top, one_mul]; rfl
      _ ≤ _ := by gcongr
  refine hle.trans_lt ?_
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 ha0), ← key]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 ha0)) hu2

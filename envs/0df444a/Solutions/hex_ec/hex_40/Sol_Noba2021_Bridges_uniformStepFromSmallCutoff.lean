-- Prove2me | solution 1 for Noba2021.Bridges.uniformStepFromSmallCutoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:21:23.217466+00:00
-- url     : https://prove2.me/submissions/60d847e3-0d8f-4ac7-ac95-4e90072b9209

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (R : ℝ → ℝ → ℝ) (energy : ℝ → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hE : Tendsto energy (𝓝[>] (0:ℝ)) (𝓝 0))
    (h : ∀ η, 0 < η → η ≤ 1 → ∃ K : ℝ, 0 ≤ K ∧
      ∀ t, 0 < t → t ≤ 1 → ∀ x, |R t x| ≤ t*(C*energy η+K*Real.sqrt t)) :
    ∀ ε > 0, ∃ δ > 0, ∀ t, 0 < t → t < δ → ∀ x, |R t x| ≤ t*ε := by
  intro ε hε
  have hc : Tendsto (fun η => C*energy η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hE
  have he := hc.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity))
  have hi : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ), η < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  have hη : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ), 0 < η ∧ η < 1 ∧ C*energy η < ε/2 := by
    filter_upwards [self_mem_nhdsWithin,hi,he] with η hp hs hv
    exact ⟨hp,hs,hv⟩
  obtain ⟨η,hη,hη₁,hη₂⟩ := hη.exists
  obtain ⟨K,hK,hstep⟩ := h η hη hη₁.le
  let δ := min 1 ((ε/(2*(K+1)))^2)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,fun t ht htδ x => ?_⟩
  have ht₁ : t ≤ 1 := htδ.le.trans (min_le_left _ _)
  have ht₂ : t < (ε/(2*(K+1)))^2 := htδ.trans_le (min_le_right _ _)
  have hs : Real.sqrt t < ε/(2*(K+1)) :=
    (Real.sqrt_lt' (by positivity)).mpr ht₂
  have hk : K*Real.sqrt t ≤ ε/2 := by
    have H := mul_le_mul_of_nonneg_left hs.le hK
    have H' : K*(ε/(2*(K+1))) ≤ ε/2 := by
      rw [← mul_div_assoc,div_le_iff₀ (show 0<2*(K+1) by positivity)]
      nlinarith
    exact H.trans H'
  exact (hstep t ht ht₁ x).trans (mul_le_mul_of_nonneg_left (by linarith) ht.le)

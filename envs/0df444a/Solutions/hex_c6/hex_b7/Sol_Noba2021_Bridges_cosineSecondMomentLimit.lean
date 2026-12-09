-- Prove2me | solution 1 for Noba2021.Bridges.cosineSecondMomentLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:42:33.663509+00:00
-- url     : https://prove2.me/submissions/51030acf-7a94-400f-838c-9c8d0150a49c

import Theorems.hex_c1.hex_95.Thm_Noba2021_Bridges_cosineSecondOrderBound
import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (h2 : Integrable (fun z : ℝ => z^2) μ) :
    Tendsto (fun ξ : ℝ => ∫ z, (1-Real.cos (ξ*z))/ξ^2 ∂μ)
      (𝓝[≠] (0:ℝ)) (𝓝 (1/2*(∫ z, z^2 ∂μ))) := by
  let G (ξ z : ℝ) := (1-Real.cos (ξ*z))/ξ^2
  have hM (ξ : ℝ) : AEStronglyMeasurable (G ξ) μ := by
    exact (by unfold G; fun_prop : Measurable (G ξ)).aestronglyMeasurable
  have hB (ξ : ℝ) : ∀ᵐ z ∂μ, ‖G ξ z‖ ≤ (1/2)*z^2 := by
    refine Eventually.of_forall (fun z => ?_)
    have H := Noba2021.Bridges.cosineSecondOrderBound (ξ*z)
    change ‖(1-Real.cos (ξ*z))/ξ^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg H.1 (sq_nonneg _))]
    by_cases h : ξ=0
    · simp [h]; positivity
    · exact (div_le_iff₀ (sq_pos_of_ne_zero h)).mpr (((H.2.1)).trans_eq (by ring))
  have hs : Tendsto (fun u : ℝ => Real.sin u/u) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
    simpa [Real.cos_zero,Real.sin_zero,div_eq_mul_inv,mul_comm] using
      (Real.hasDerivAt_sin 0).tendsto_slope_zero
  have hP (z : ℝ) : Tendsto (fun ξ : ℝ => G ξ z) (𝓝[≠] (0:ℝ)) (𝓝 ((1/2)*z^2)) := by
    by_cases hz : z=0
    · simpa [G,hz] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) _ _)
    · let c := z/2
      have hc : c ≠ 0 := div_ne_zero hz (by norm_num)
      have hN : Tendsto (fun ξ : ℝ => ξ*c) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
        · have hh : Continuous (fun ξ : ℝ => ξ*c) := continuous_id.mul continuous_const
          have hg := (hh.tendsto 0).mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
          simpa only [zero_mul] using hg
        · filter_upwards [self_mem_nhdsWithin] with ξ hξ
          exact mul_ne_zero hξ hc
      have H := ((hs.comp hN).pow 2).mul_const (2*c^2)
      have hh : (1:ℝ)^2*(2*c^2)=(1/2)*z^2 := by dsimp [c]; ring
      rw [hh] at H
      refine H.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ξ hξ
      have hξ' : ξ ≠ 0 := hξ
      have hcos : Real.cos (ξ*z)=1-2*Real.sin (ξ*c)^2 := by
        rw [← Real.cos_two_mul_eq_one_sub,show 2*(ξ*c)=ξ*z by dsimp [c]; ring]
      change (Real.sin (ξ*c)/(ξ*c))^2*(2*c^2) = G ξ z
      unfold G
      rw [hcos]
      field_simp [hc,hξ'] <;> ring
  have H := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (F:=G)
    (f:=fun z : ℝ => (1/2)*z^2) (fun z : ℝ => (1/2)*z^2)
    (Eventually.of_forall hM) (Eventually.of_forall hB) (h2.const_mul _) (Eventually.of_forall hP)
  rw [integral_const_mul] at H
  exact H

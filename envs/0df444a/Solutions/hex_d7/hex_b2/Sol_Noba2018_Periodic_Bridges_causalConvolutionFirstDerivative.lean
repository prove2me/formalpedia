-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.causalConvolutionFirstDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:51:43.252225+00:00
-- url     : https://prove2.me/submissions/d6fedcb0-c3f5-4f5e-8d4d-bd7704fc41b7

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (U A ρ : ℝ → ℝ)
    (hU : Continuous U) (hA : Measurable A)
    (hU0 : ∀ t ≤ 0, U t = 0) (hA0 : ∀ t < 0, A t = 0)
    (hDeriv : ∀ t ≠ 0, HasDerivAt U (A t) t)
    (s x : ℝ) (hx : 0 < x) (hxs : x < s) (K : ℝ≥0)
    (hUL : LipschitzOnWith K U (Iic s))
    (hρ : IntegrableOn ρ (Ioo (0:ℝ) s)) :
    HasDerivAt (fun t => ∫ u in Ioo (0 : ℝ) t, ρ u*U (t-u))
      (∫ u in Ioo (0 : ℝ) x, ρ u*A (x-u)) x := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 s)
  let F (t u : ℝ) := ρ u*U (t-u)
  let G (u : ℝ) := ρ u*A (x-u)
  have he : ∀ᵐ u ∂μ, u ∈ Ioo (0 : ℝ) s := ae_restrict_mem measurableSet_Ioo
  have hatom : ∀ᵐ u ∂μ, u ≠ x := by
    rw [ae_iff]
    simp [μ]
  have hFam (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    hρ.aestronglyMeasurable.mul
      ((hU.comp (continuous_const.sub continuous_id)).measurable.aestronglyMeasurable)
  have hGam : AEStronglyMeasurable G μ :=
    hρ.aestronglyMeasurable.mul ((hA.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
  have H (t : ℝ) (ht : t ∈ Ioo 0 s) :
      (∫ u, F t u ∂μ) = ∫ u in Ioo (0:ℝ) t, F t u := by
    let T := Ioo (0:ℝ) t
    have H₀ : (F t) =ᵐ[μ] T.indicator (F t) := by
      filter_upwards [he] with u hu
      by_cases hz : u ∈ T
      · simp [Set.indicator_of_mem hz]
      · have htu : t ≤ u := le_of_not_gt fun h => hz ⟨hu.1,h⟩
        simp [Set.indicator_of_notMem hz,F,hU0 _ (sub_nonpos.mpr htu)]
    rw [integral_congr_ae H₀,integral_indicator measurableSet_Ioo]
    change (∫ u, F t u ∂((volume.restrict (Ioo (0:ℝ) s)).restrict T)) = _
    rw [Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_right ht.2.le)]
  have Hb : (∫ u, G u ∂μ) = ∫ u in Ioo (0:ℝ) x, G u := by
    let T := Ioo (0:ℝ) x
    have H₀ : G =ᵐ[μ] T.indicator G := by
      filter_upwards [he,hatom] with u hu hne
      by_cases hz : u ∈ T
      · simp [Set.indicator_of_mem hz]
      · have htu : x < u := lt_of_le_of_ne (le_of_not_gt fun h => hz ⟨hu.1,h⟩) hne.symm
        simp [Set.indicator_of_notMem hz,G,hA0 _ (sub_neg.mpr htu)]
    rw [integral_congr_ae H₀,integral_indicator measurableSet_Ioo]
    change (∫ u, G u ∂((volume.restrict (Ioo (0:ℝ) s)).restrict T)) = _
    rw [Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_right hxs.le)]
  have hB (u : ℝ) (hu : u ∈ Ioo (0:ℝ) s) : ‖U (x-u)‖ ≤ (K:ℝ)*s := by
    have hxus : x-u ∈ Iic s := mem_Iic.mpr (by linarith [hu.1])
    have hs0 : 0 ∈ Iic s := mem_Iic.mpr (hx.le.trans hxs.le)
    have hL := lipschitzOnWith_iff_norm_sub_le.1 hUL hxus hs0
    rw [hU0 0 le_rfl,sub_zero,sub_zero,Real.norm_eq_abs] at hL
    have hd : |x-u| ≤ s := abs_le.mpr ⟨by linarith [hu.2],by linarith [hu.1]⟩
    exact hL.trans (mul_le_mul_of_nonneg_left hd K.2)
  have hFI : Integrable (F x) μ := by
    apply (hρ.norm.mul_const ((K:ℝ)*s)).mono' (hFam x)
    exact he.mono fun u hu => by
      dsimp [F]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hB u hu) (abs_nonneg _)
  have hBound : Integrable (fun u => (K:ℝ)*‖ρ u‖) μ := hρ.norm.const_mul _
  have hLip : ∀ᵐ u ∂μ, LipschitzOnWith (Real.nnabs ((K:ℝ)*‖ρ u‖)) (F · u) (Ioo 0 s) := by
    filter_upwards [he] with u hu
    apply lipschitzOnWith_iff_norm_sub_le.2
    intro a ha b hb
    have hau : a-u ∈ Iic s := mem_Iic.mpr (by linarith [ha.2,hu.1])
    have hbu : b-u ∈ Iic s := mem_Iic.mpr (by linarith [hb.2,hu.1])
    have hE := lipschitzOnWith_iff_norm_sub_le.1 hUL hau hbu
    rw [show (a-u)-(b-u) = a-b by ring] at hE
    have hE' := mul_le_mul_of_nonneg_left hE (norm_nonneg (ρ u))
    have hc : 0 ≤ (K:ℝ)*‖ρ u‖ := mul_nonneg K.2 (norm_nonneg _)
    change ‖ρ u*U (a-u)-ρ u*U (b-u)‖ ≤ (Real.nnabs ((K:ℝ)*‖ρ u‖):ℝ)*‖a-b‖
    rw [← mul_sub,norm_mul,Real.coe_nnabs,abs_of_nonneg hc]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hE'
  have hD : ∀ᵐ u ∂μ, HasDerivAt (F · u) (G u) x := by
    filter_upwards [hatom] with u hu
    have h' : x-u ≠ 0 := sub_ne_zero.mpr hu.symm
    have H := (hDeriv (x-u) h').comp x ((hasDerivAt_id x).sub_const u)
    exact (by simpa only [Function.comp_def,id_eq,mul_one] using H.const_mul (ρ u))
  have D := (hasDerivAt_integral_of_dominated_loc_of_lip (Ioo_mem_nhds hx hxs)
    (Eventually.of_forall hFam) hFI hGam hLip hBound hD).2
  rw [Hb] at D
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx hxs] with t ht
  exact (H t ht).symm

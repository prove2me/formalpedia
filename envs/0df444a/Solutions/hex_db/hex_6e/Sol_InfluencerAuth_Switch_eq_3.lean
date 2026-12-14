-- Prove2me | solution 1 for InfluencerAuth.Switch.eq_3
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:54.360795+00:00
-- url     : https://prove2.me/submissions/7b4ef283-9e42-4f71-affa-b59ecd6181b8

import Mathlib
import Definitions.hex_e6.hex_25.Def_InfluencerAuth_Switch_Model
import Definitions.hex_d1.hex_1d.Def_InfluencerAuth_Switch_ClosedForms

open MeasureTheory Set Filter Topology InfluencerAuth.Switch

private lemma hasDerivAt_inauthIntegrand (c t a : ℝ) (ht : 0 < t) (ha : 0 < a) (ha' : a < 1) :
    HasDerivAt (fun x => c / (1 + ((1 - x) / x) * t))
      (c * t / (a + (1 - a) * t) ^ 2) a := by
  have hd : 0 < a + (1 - a) * t := add_pos ha (mul_pos (sub_pos.mpr ha') ht)
  have hi := hasDerivAt_id' a
  have hq := (hi.const_mul c).fun_div (hi.fun_add ((hi.const_sub 1).mul_const t)) hd.ne'
  rw [show c * t = c * 1 * (a + (1 - a) * t) - c * a * (1 + -1 * t) by ring]
  refine hq.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ha] with x hx
  change c / (1 + (1 - x) / x * t) = c * x / (x + (1 - x) * t)
  rw [← div_div_eq_mul_div, add_div, div_self (ne_of_gt hx), div_mul_eq_mul_div]

theorem solution (γ φ β r : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hφ : 1 < φ)
    (hβ : 0 < β) (hr : 0 < r) (hγφ : 1 < γ * φ) :
    ∀ A ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun a => inauthValue γ φ β r a) (margValue γ φ β r A) A := by
  intro A hA
  obtain ⟨hA0, hA1⟩ := hA
  have hhalf := half_pos hA0
  have hprofit := zero_lt_one.trans hγφ
  let F (a s : ℝ) := Real.exp (-r * s) * (γ * φ) /
    (1 + ((1 - a) / a) * Real.exp (-(γ * β) * s))
  let D (a s : ℝ) := Real.exp (-(γ * β + r) * s) * (γ * φ) /
    (a + (1 - a) * Real.exp (-(γ * β) * s)) ^ 2
  let B (s : ℝ) := Real.exp (-(γ * β + r) * s) * (γ * φ) / (A / 2) ^ 2
  have hm (a : ℝ) : Measurable (F a) := by unfold F; fun_prop
  have hd : Measurable (D A) := by unfold D; fun_prop
  have hB : Integrable B (volume.restrict (Ioi 0)) := by
    have hneg := neg_lt_zero.mpr (add_pos (mul_pos hγ0 hβ) hr)
    exact (Integrable.mul_const (integrableOn_exp_mul_Ioi hneg 0) (γ * φ)).div_const _
  have hF : Integrable (F A) (volume.restrict (Ioi 0)) := by
    refine (Integrable.mul_const (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0)
      (γ * φ)).mono' (hm A).aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro s
    have hden : 1 ≤ 1 + ((1 - A) / A) * Real.exp (-(γ * β) * s) :=
      le_add_of_nonneg_right (mul_nonneg (div_nonneg (sub_nonneg.mpr hA1.le) hA0.le)
        (Real.exp_pos _).le)
    have hn := (mul_pos (Real.exp_pos (-r * s)) hprofit).le
    unfold F
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn (zero_le_one.trans hden))]
    exact div_le_self hn hden
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (Ioo_mem_nhds (half_lt_self hA0) hA1)
    (Eventually.of_forall fun a => (hm a).aestronglyMeasurable) hF
    hd.aestronglyMeasurable ?_ hB ?_).2
  · apply Eventually.of_forall
    intro s a ha
    have hden : A / 2 ≤ a + (1 - a) * Real.exp (-(γ * β) * s) :=
      ha.1.le.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha.2.le)
        (Real.exp_pos _).le))
    have hn := (mul_pos (Real.exp_pos (-(γ * β + r) * s)) hprofit).le
    unfold D B
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn (sq_nonneg _))]
    exact div_le_div_of_nonneg_left hn (pow_pos hhalf 2) (pow_le_pow_left₀ hhalf.le hden 2)
  · apply Eventually.of_forall
    intro s a ha
    unfold F D
    rw [show -(γ * β + r) * s = -r * s + -(γ * β) * s by ring, Real.exp_add,
      mul_right_comm (Real.exp (-r * s))]
    exact hasDerivAt_inauthIntegrand _ _ _ (Real.exp_pos _) (hhalf.trans ha.1) ha.2

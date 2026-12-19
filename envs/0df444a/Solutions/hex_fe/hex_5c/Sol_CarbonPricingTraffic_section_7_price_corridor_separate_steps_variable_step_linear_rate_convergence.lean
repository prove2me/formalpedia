-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_variable_step_linear_rate_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:25:11.48282+00:00
-- url     : https://prove2.me/submissions/7da4aa4d-b50f-40da-8ad2-80948ffca484

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_73.hex_1c.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_variable_step_linear_rate

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ) (hκ0 : 0 < κ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (η : ℕ → ℝ) (hη : ∀ k, 0 < η k) (hηκ : ∀ k, η k * κ ≤ 1)
    (hηC : ∀ k, η k * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + η k * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))))
    (hdiv : Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, η k) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n => ∑ j, (lam n j - ls j) ^ 2 / w j) Filter.atTop (nhds 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds ls) := by
  have hbd := fun n => (section_7_price_corridor_separate_steps_variable_step_linear_rate N τ μ hμ hsm g B w hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ η hη hηκ hηC lam h0 hstep n).2
  have hbd1 := fun n => (section_7_price_corridor_separate_steps_variable_step_linear_rate N τ μ hμ hsm g B w hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ η hη hηκ hηC lam h0 hstep n).1
  have hS0 : ∀ n, 0 ≤ ∑ j, (lam n j - ls j) ^ 2 / w j :=
    fun n => Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le
  have hexp : Filter.Tendsto (fun n => Real.exp (-(κ * ∑ k ∈ Finset.range n, η k)))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hdiv.const_mul_atTop hκ0)
  have hd2 : Filter.Tendsto (fun n => ∑ j, (lam n j - ls j) ^ 2 / w j) Filter.atTop (nhds 0) := by
    have h := hexp.mul_const (∑ j, (lam 0 j - ls j) ^ 2 / w j)
    rw [zero_mul] at h
    exact squeeze_zero hS0 (fun n => (hbd1 n).trans (hbd n)) h
  refine ⟨hd2, ?_⟩
  have hsq0 : ∀ a : ℕ → ℝ, Filter.Tendsto (fun k => a k ^ 2) Filter.atTop (nhds 0) →
      Filter.Tendsto a Filter.atTop (nhds 0) := by
    intro a h1
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using h2
  rw [tendsto_pi_nhds]
  intro j
  have h1 : Filter.Tendsto (fun n => (lam n j - ls j) ^ 2 / w j) Filter.atTop (nhds 0) :=
    squeeze_zero (fun n => div_nonneg (sq_nonneg _) (hw j).le)
      (fun n => Finset.single_le_sum (f := fun i => (lam n i - ls i) ^ 2 / w i)
        (fun i _ => div_nonneg (sq_nonneg _) (hw i).le) (Finset.mem_univ j)) hd2
  have h2 : Filter.Tendsto (fun n => (lam n j - ls j) ^ 2) Filter.atTop (nhds 0) := by
    have := h1.const_mul (w j)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    field_simp [(hw j).ne']
  have h3 := hsq0 _ h2
  rw [tendsto_zero_iff_norm_tendsto_zero] at h3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact h3

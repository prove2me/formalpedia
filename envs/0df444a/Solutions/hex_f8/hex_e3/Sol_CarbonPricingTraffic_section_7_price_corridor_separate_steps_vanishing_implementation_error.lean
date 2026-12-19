-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_vanishing_implementation_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:52:21.888802+00:00
-- url     : https://prove2.me/submissions/cf1fa36b-5d38-4143-86b0-249bec5b1577

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_00.hex_be.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_implementation_error
import Theorems.hex_79.hex_bc.Thm_CarbonPricingTraffic_section_7_flow_emission_convergence_of_price_convergence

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
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (δ : ℕ → J → ℝ) (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hpos : ∀ k j, 0 ≤ lam (k + 1) j)
    (himpl : ∀ k j, |lam (k + 1) j -
      min (hi j) (max (lo j) (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))| ≤ δ k j)
    (hδlim : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds ls) ∧
      Filter.Tendsto (fun k => xs (lam k)) Filter.atTop (nhds xstar) ∧
      ∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k))) Filter.atTop
        (nhds (Inst.totalExt (Inst.constExt g) j xstar)) := by
  have hone := (section_7_price_corridor_separate_steps_implementation_error N τ μ hμ hsm g B w hw xs
    hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hακ hαC δ lam h0 hpos himpl).1
  set s : ℕ → ℝ := fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) with hs
  set D : ℕ → ℝ := fun k => Real.sqrt (∑ j, δ k j ^ 2 / w j) with hD
  set q := Real.sqrt (1 - α * κ) with hqdef
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := by
    rw [hqdef, Real.sqrt_lt' one_pos]
    nlinarith [mul_pos hα hκ0]
  have hDlim : Filter.Tendsto D Filter.atTop (nhds 0) := by
    have hj : ∀ j, Filter.Tendsto (fun k => δ k j ^ 2 / w j) Filter.atTop (nhds 0) := by
      intro j
      have h3 := (((tendsto_pi_nhds.mp hδlim j)).pow 2).div_const (w j)
      simpa using h3
    have h4 := tendsto_finsetSum Finset.univ (fun j _ => hj j)
    have h5 := (Real.continuous_sqrt.tendsto _).comp h4
    simpa [Function.comp_def, hD] using h5
  have hd : Filter.Tendsto s Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hV : 0 < ε * (1 - q) / 2 := by
      have : 0 < 1 - q := by linarith
      positivity
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hDlim.eventually (gt_mem_nhds hV))
    have hind : ∀ m, s (K + m) ≤ q ^ m * s K + ε / 2 := by
      intro m
      induction m with
      | zero => simp; linarith
      | succ m ih =>
        have h1 : s (K + m + 1) ≤ q * s (K + m) + D (K + m) := hone (K + m)
        have h2 := hK (K + m) (by omega)
        have h3 : q * s (K + m) ≤ q * (q ^ m * s K + ε / 2) := mul_le_mul_of_nonneg_left ih hq0
        rw [show K + (m + 1) = K + m + 1 by omega]
        have h4 : q * (q ^ m * s K + ε / 2) + ε * (1 - q) / 2 = q ^ (m + 1) * s K + ε / 2 := by
          ring
        linarith
    have hpow : Filter.Tendsto (fun m => q ^ m * s K) Filter.atTop (nhds 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (s K)
      simpa using this
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hpow.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨K + M, fun n hn => ?_⟩
    have h1 := hind (n - K)
    have h2 := hM (n - K) (by omega)
    rw [show K + (n - K) = n by omega] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith
  have hlam : Filter.Tendsto lam Filter.atTop (nhds ls) := by
    have hsq0 : ∀ a : ℕ → ℝ, Filter.Tendsto (fun k => a k ^ 2) Filter.atTop (nhds 0) →
        Filter.Tendsto a Filter.atTop (nhds 0) := by
      intro a h1
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
      simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [Real.norm_eq_abs] using h2
    have hd2 : Filter.Tendsto (fun n => ∑ j, (lam n j - ls j) ^ 2 / w j) Filter.atTop (nhds 0) := by
      have := hd.pow 2
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
      refine this.congr fun n => ?_
      rw [hs, Real.sq_sqrt (Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le)]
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
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => exact hpos k j
  have hbr := section_7_flow_emission_convergence_of_price_convergence N τ μ hμ hsm g ls xstar hxstar lam (fun k => xs (lam k))
    (fun k => hxs (lam k) (hnn k)) hlam
  exact ⟨hd, hlam, hbr.2.1, hbr.2.2⟩

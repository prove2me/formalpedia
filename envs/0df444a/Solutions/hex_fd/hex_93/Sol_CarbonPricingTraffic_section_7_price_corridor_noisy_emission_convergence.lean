-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_emission_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:52:46.006682+00:00
-- url     : https://prove2.me/submissions/024fe7a3-55d3-42b8-ba56-ac0d51ab6db7

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_97.hex_38.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_convergence

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (hlohi : ∀ j, lo j ≤ hi j)
    (α : ℝ) (hα : 0 < α) (hαC : α * ∑ j, ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * (obs k j - B j))))
    (hnoise : Summable fun k =>
      Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, lo j ≤ lb j ∧ lb j ≤ hi j) ∧
      xb ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lo j < lb j → B j ≤ Inst.totalExt (Inst.constExt g) j xb) ∧
      (∀ j, lb j < hi j → Inst.totalExt (Inst.constExt g) j xb ≤ B j) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop
        (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, lb j < hi j → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        Inst.totalExt (Inst.constExt g) j (xs (lam k)) ≤ B j + ε ∧ obs k j ≤ B j + ε) ∧
      (∀ j, lo j < lb j → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        B j - ε ≤ Inst.totalExt (Inst.constExt g) j (xs (lam k)) ∧ B j - ε ≤ obs k j) := by
  obtain ⟨lb, xb, hlb, hxb, hup, hdown, hlam, hflow⟩ :=
    section_7_price_corridor_noisy_convergence N τ hτ μ hμ hsm g B lo hi hlo hlohi
      α hα hαC xs hxs lam h0 obs hstep hnoise
  have hsq0 : ∀ a : ℕ → ℝ, Filter.Tendsto (fun k => a k ^ 2) Filter.atTop (nhds 0) →
      Filter.Tendsto a Filter.atTop (nhds 0) := by
    intro a h1
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using h2
  have hco : ∀ ip, Filter.Tendsto (fun k => xs (lam k) ip) Filter.atTop (nhds (xb ip)) := by
    intro ip
    have h1 : Filter.Tendsto (fun k => (xs (lam k) ip - xb ip) ^ 2) Filter.atTop (nhds 0) :=
      squeeze_zero (fun k => sq_nonneg _)
        (fun k => Finset.single_le_sum (f := fun i => (xs (lam k) i - xb i) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ ip)) hflow
    have h3 := hsq0 _ h1
    rw [tendsto_zero_iff_norm_tendsto_zero] at h3
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact h3
  have hGt : ∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
      Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xb)) := by
    intro j
    simp only [Inst.totalExt, Inst.constExt]
    exact tendsto_finsetSum _ fun ip _ => (hco ip).const_mul _
  have hν := hnoise.tendsto_atTop_zero
  have hobs : ∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop
      (nhds (Inst.totalExt (Inst.constExt g) j xb)) := by
    intro j
    have hd : Filter.Tendsto (fun k => obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hν
      rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (Finset.single_le_sum
        (f := fun i => (obs k i - Inst.totalExt (Inst.constExt g) i (xs (lam k))) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j))
    have := hd.add (hGt j)
    simpa only [sub_add_cancel, zero_add] using this
  refine ⟨lb, xb, hlb, hxb, hup, hdown, hlam, hGt, hobs, fun j hj ε hε => ?_, fun j hj ε hε => ?_⟩
  · have hlt : Inst.totalExt (Inst.constExt g) j xb < B j + ε := by
      have := hdown j hj; linarith
    exact (((hGt j).eventually (gt_mem_nhds hlt)).and ((hobs j).eventually (gt_mem_nhds hlt))).mono
      fun k hk => ⟨hk.1.le, hk.2.le⟩
  · have hlt : B j - ε < Inst.totalExt (Inst.constExt g) j xb := by
      have := hup j hj; linarith
    exact (((hGt j).eventually (lt_mem_nhds hlt)).and ((hobs j).eventually (lt_mem_nhds hlt))).mono
      fun k hk => ⟨hk.1.le, hk.2.le⟩

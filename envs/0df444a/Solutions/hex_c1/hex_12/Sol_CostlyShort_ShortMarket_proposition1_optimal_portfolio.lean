-- Prove2me | solution 1 for CostlyShort.ShortMarket.proposition1_optimal_portfolio
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:51.02477+00:00
-- url     : https://prove2.me/submissions/a5048756-a4fc-4190-8cfd-47f443aa8423

import Mathlib
import Definitions.hex_86.hex_11.Def_CostlyShort_ShortMarket_Setting

open CostlyShort.ShortMarket

private lemma portfolio_gap {σ₁ σ₂ φ γ θ₁ θ₂ : ℝ} (hσ₁ : 0 < σ₁)
    (h7 : θ₂ = θ₁ + γ) (t : ℝ) (p : ℝ × ℝ) :
    t ^ 2 / 2 - mvObjective σ₁ σ₂ (φ * σ₁) (γ * σ₁) θ₁ θ₂ p =
      (p.1 * σ₁ + p.2 * σ₂ - t) ^ 2 / 2 +
      (t - θ₂) * (max (p.1 * σ₁) 0 + p.2 * σ₂) +
      (θ₁ + φ - t) * max (-(p.1 * σ₁)) 0 := by
  unfold mvObjective lendingFlow
  rcases le_total 0 p.1 with h | h
  · have hu := mul_nonneg h hσ₁.le
    rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), max_eq_left hu,
      max_eq_right (neg_nonpos.mpr hu), h7]
    ring
  · have hu := mul_nonpos_of_nonpos_of_nonneg h hσ₁.le
    rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), max_eq_right hu,
      max_eq_left (neg_nonneg.mpr hu), h7]
    ring

private lemma portfolio_bound {σ₁ σ₂ φ γ θ₁ θ₂ t : ℝ} (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) (h7 : θ₂ = θ₁ + γ) (hl : θ₂ ≤ t) (hr : t ≤ θ₁ + φ)
    (p : ℝ × ℝ) (hp : 0 ≤ p.2) :
    mvObjective σ₁ σ₂ (φ * σ₁) (γ * σ₁) θ₁ θ₂ p ≤ t ^ 2 / 2 ∧
    (mvObjective σ₁ σ₂ (φ * σ₁) (γ * σ₁) θ₁ θ₂ p = t ^ 2 / 2 →
      p.1 * σ₁ + p.2 * σ₂ = t ∧
      (t < θ₁ + φ → 0 ≤ p.1 * σ₁) ∧ (θ₂ < t → p.2 * σ₂ = 0)) := by
  have hv := mul_nonneg hp hσ₂.le
  have hu := le_max_right (p.1 * σ₁) 0
  have hsq := div_nonneg (sq_nonneg (p.1 * σ₁ + p.2 * σ₂ - t)) (by norm_num : (0 : ℝ) ≤ 2)
  have hlong := mul_nonneg (sub_nonneg.mpr hl) (add_nonneg hu hv)
  have hshort := mul_nonneg (sub_nonneg.mpr hr) (le_max_right (-(p.1 * σ₁)) 0)
  have gap := portfolio_gap (σ₂ := σ₂) (φ := φ) hσ₁ h7 t p
  constructor
  · apply sub_nonneg.mp
    rw [gap]
    exact add_nonneg (add_nonneg hsq hlong) hshort
  intro heq
  rw [heq, sub_self] at gap
  obtain ⟨hs, hn⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg hsq hlong) hshort).mp gap.symm
  obtain ⟨hsq0, hl0⟩ := (add_eq_zero_iff_of_nonneg hsq hlong).mp hs
  refine ⟨?_, ?_, ?_⟩
  · apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linarith only [hsq0]
  · intro ht
    have hn0 := (mul_eq_zero.mp hn).resolve_left (sub_pos.mpr ht).ne'
    exact neg_nonpos.mp (hn0 ▸ le_max_left (-(p.1 * σ₁)) 0)
  · intro ht
    have hl' := (mul_eq_zero.mp hl0).resolve_left (sub_pos.mpr ht).ne'
    exact ((add_eq_zero_iff_of_nonneg hu hv).mp hl').2

theorem solution (σ₁ σ₂ φ γ θ₁ θ₂ : ℝ)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (h7 : θ₂ = θ₁ + γ) (hφγ : γ ≤ φ) :
    (∀ p : ℝ × ℝ, IsProp1Portfolio σ₁ σ₂ φ θ₁ θ₂ p →
        IsOptimalFractions σ₁ σ₂ (φ * σ₁) (γ * σ₁) θ₁ θ₂ p) ∧
      (γ < φ → ∀ p : ℝ × ℝ, IsOptimalFractions σ₁ σ₂ (φ * σ₁) (γ * σ₁) θ₁ θ₂ p →
        IsProp1Portfolio σ₁ σ₂ φ θ₁ θ₂ p) := by
  let t := if 0 ≤ θ₂ then θ₂ else if θ₁ + φ ≤ 0 then θ₁ + φ else 0
  have hl : θ₂ ≤ t := by unfold t; split_ifs <;> linarith
  have hr : t ≤ θ₁ + φ := by unfold t; split_ifs <;> linarith
  have hz (hb : 0 ≤ θ₂) : (if θ₁ + φ ≤ 0 then θ₁ + φ else 0) = 0 := by
    split <;> linarith
  have attain (p : ℝ × ℝ) (hp : IsProp1Portfolio σ₁ σ₂ φ θ₁ θ₂ p) :
      0 ≤ p.2 ∧ mvObjective σ₁ σ₂ (φ * σ₁) (γ * σ₁) θ₁ θ₂ p = t ^ 2 / 2 := by
    obtain ⟨x, hx, hu, hv⟩ := hp
    constructor
    · apply (mul_nonneg_iff_of_pos_right hσ₂).mp
      rw [hv]
      split
      · next hb => exact sub_nonneg.mpr (hx hb).2
      · exact le_rfl
    · apply Eq.symm
      apply sub_eq_zero.mp
      rw [portfolio_gap hσ₁ h7, hu, hv]
      by_cases hb : 0 ≤ θ₂
      · simp only [t, if_pos hb, hz hb, add_zero, max_eq_right (neg_nonpos.mpr (hx hb).1)]
        ring
      · by_cases hc : θ₁ + φ ≤ 0 <;> simp [t, hb, hc]
  have bound := portfolio_bound hσ₁ hσ₂ h7 hl hr
  constructor
  · intro p hp
    obtain ⟨hf, he⟩ := attain p hp
    exact ⟨hf, fun q hq => (bound q hq).1.trans_eq he.symm⟩
  · intro hstrict p hp
    let q : ℝ × ℝ := ((if θ₁ + φ ≤ 0 then θ₁ + φ else 0) / σ₁,
      (if 0 ≤ θ₂ then θ₂ else 0) / σ₂)
    have hq : IsProp1Portfolio σ₁ σ₂ φ θ₁ θ₂ q := by
      refine ⟨0, fun hb => ⟨le_rfl, hb⟩, ?_, ?_⟩ <;>
        simp [q, div_mul_cancel₀ _ hσ₁.ne', div_mul_cancel₀ _ hσ₂.ne']
    obtain ⟨hf, he⟩ := attain q hq
    obtain ⟨hbound, heq⟩ := bound p hp.1
    obtain ⟨ht, hu, hv⟩ := heq (le_antisymm hbound (he.ge.trans (hp.2 q hf)))
    by_cases hb : 0 ≤ θ₂
    · have ht' : t = θ₂ := if_pos hb
      have hnonneg := hu (by linarith)
      have hv' := mul_nonneg hp.1 hσ₂.le
      refine ⟨p.1 * σ₁, fun _ => ⟨hnonneg, by linarith⟩, ?_, ?_⟩
      · rw [if_pos hb, hz hb, add_zero]
      · rw [if_pos hb]
        linarith
    · have hv' := hv (by unfold t; split_ifs <;> linarith)
      refine ⟨0, fun h => (hb h).elim, ?_, ?_⟩
      · rw [hv', add_zero] at ht
        simpa [t, hb] using ht
      · rw [if_neg hb, hv']

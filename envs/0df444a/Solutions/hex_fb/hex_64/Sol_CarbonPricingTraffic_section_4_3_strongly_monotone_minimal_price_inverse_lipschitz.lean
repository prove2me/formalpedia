-- Prove2me | solution 1 for CarbonPricingTraffic.section_4_3_strongly_monotone_minimal_price_inverse_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:00:54.665802+00:00
-- url     : https://prove2.me/submissions/b0005e8c-44b2-4cc2-90f0-ee5c3aa8e6ac

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz
import Theorems.hex_cd.hex_ea.Thm_CarbonPricingTraffic_lemma_3_1_wardrop_existence

namespace CarbonPricingTraffic.GIL

/-- Quantitative monotonicity of emissions for strongly monotone travel times. -/
lemma sens (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (l₁ l₂ : ℝ) (h12 : l₁ ≤ l₂) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE1 τ g0 l₁) (hx₂ : x₂ ∈ N.WE1 τ g0 l₂) :
    μ * (N.G1 g0 x₁ - N.G1 g0 x₂) ≤ (l₂ - l₁) * ∑ ip, g0 ip ^ 2 := by
  have h := (lemma_4_1_strongly_monotone_lipschitz N (J := Unit) τ μ hμ hsm (fun _ => g0)
    (fun _ => l₁) (fun _ => l₂) x₁ x₂ hx₁ hx₂).1
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  have h' : μ * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤ (l₂ - l₁) * (N.G1 g0 x₁ - N.G1 g0 x₂) := by
    have e : Inst.totalExt (Inst.constExt fun _ : Unit => g0) default x₂ = N.G1 g0 x₂ := rfl
    have e' : Inst.totalExt (Inst.constExt fun _ : Unit => g0) default x₁ = N.G1 g0 x₁ := rfl
    rw [e, e'] at h
    linarith
  set D := ∑ ip, (x₂ ip - x₁ ip) ^ 2
  set E := ∑ ip, g0 ip ^ 2
  set Δ := N.G1 g0 x₁ - N.G1 g0 x₂
  have hCS : Δ ^ 2 ≤ E * D := by
    have hG : Δ = ∑ ip, g0 ip * (x₁ ip - x₂ ip) := by
      simp only [Δ, Inst.G1, ← Finset.sum_sub_distrib, mul_sub]
    rw [hG]
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g0 (fun ip => x₁ ip - x₂ ip)
    have hsw : ∑ ip, (x₁ ip - x₂ ip) ^ 2 = D := by
      apply Finset.sum_congr rfl; intro ip _; ring
    simpa [hsw, E] using this
  have hE : 0 ≤ E := Finset.sum_nonneg fun ip _ => sq_nonneg _
  have hD : 0 ≤ D := Finset.sum_nonneg fun ip _ => sq_nonneg _
  rcases le_or_gt Δ 0 with hneg | hpos
  · nlinarith
  · -- μ Δ² ≤ E μ D ≤ E (l₂ - l₁) Δ
    have h1 : μ * Δ ^ 2 ≤ E * ((l₂ - l₁) * Δ) := by
      calc μ * Δ ^ 2 ≤ μ * (E * D) := mul_le_mul_of_nonneg_left hCS hμ.le
        _ = E * (μ * D) := by ring
        _ ≤ E * ((l₂ - l₁) * Δ) := mul_le_mul_of_nonneg_left h' hE
    have h2 : (μ * Δ) * Δ ≤ ((l₂ - l₁) * E) * Δ := by nlinarith
    exact le_of_mul_le_mul_right h2 hpos

end CarbonPricingTraffic.GIL

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ)
    (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) :
    ∀ B₁ B₂ l₁ l₂ : ℝ, B₁ ≤ B₂ → (∀ x₀ ∈ N.WE1 τ g0 0, B₂ ≤ N.G1 g0 x₀) →
      IsLeast {l | 0 ≤ l ∧ ∃ x ∈ N.WE1 τ g0 l, N.G1 g0 x ≤ B₁} l₁ →
      IsLeast {l | 0 ≤ l ∧ ∃ x ∈ N.WE1 τ g0 l, N.G1 g0 x ≤ B₂} l₂ →
      μ * (B₂ - B₁) ≤ (l₁ - l₂) * ∑ ip, g0 ip ^ 2 := by
  intro B₁ B₂ l₁ l₂ hB h0 ⟨⟨hl₁0, y₁, hy₁, hy₁B⟩, _⟩ ⟨⟨hl₂0, y₂, hy₂, hy₂B⟩, hl₂min⟩
  set E := ∑ ip, g0 ip ^ 2 with hEdef
  have hE : 0 ≤ E := Finset.sum_nonneg fun ip _ => sq_nonneg _
  -- equilibria exist at every price
  have hex : ∀ l : ℝ, ∃ z, z ∈ N.WE1 τ g0 l := by
    intro l
    have hc : ContinuousOn (Inst.pricedCost τ (N.single g0) (fun _ => l)) N.feasible := by
      apply continuousOn_pi.mpr
      intro ip
      simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton]
      exact ((continuous_apply ip).comp_continuousOn hτ).add continuousOn_const
    obtain ⟨z, -, -, hz⟩ := lemma_3_1_wardrop_existence N _ hc
    exact ⟨z, hz⟩
  have h21 : l₂ ≤ l₁ := hl₂min ⟨hl₁0, y₁, hy₁, hy₁B.trans hB⟩
  -- tightness: `G(y₂) ≥ B₂`
  have htight : B₂ ≤ N.G1 g0 y₂ := by
    rcases eq_or_lt_of_le hl₂0 with h | hpos
    · subst h; exact h0 y₂ hy₂
    · by_contra hlt
      push Not at hlt
      set ε := B₂ - N.G1 g0 y₂ with hε
      have hε0 : 0 < ε := by linarith
      set h := min (l₂ / 2) (μ * ε / (2 * (E + 1))) with hh
      have hh0 : 0 < h := lt_min (by linarith) (by apply div_pos (by positivity) (by linarith))
      have hh1 : h ≤ l₂ / 2 := min_le_left _ _
      have hh2 : h ≤ μ * ε / (2 * (E + 1)) := min_le_right _ _
      obtain ⟨z, hz⟩ := hex (l₂ - h)
      have hs := GIL.sens N τ μ hμ hsm g0 (l₂ - h) l₂ (by linarith) z y₂ hz hy₂
      have hh2' : h * (2 * (E + 1)) ≤ μ * ε := by rwa [le_div_iff₀ (by linarith)] at hh2
      have hzB : N.G1 g0 z ≤ B₂ := by
        have : μ * (N.G1 g0 z - N.G1 g0 y₂) ≤ μ * ε := by
          calc μ * (N.G1 g0 z - N.G1 g0 y₂) ≤ (l₂ - (l₂ - h)) * E := hs
            _ = h * E := by ring
            _ ≤ μ * ε := by nlinarith
        have := le_of_mul_le_mul_left this hμ
        linarith
      have := hl₂min ⟨by linarith, z, hz, hzB⟩
      linarith
  have hs := GIL.sens N τ μ hμ hsm g0 l₂ l₁ h21 y₂ y₁ hy₂ hy₁
  have : μ * (B₂ - B₁) ≤ μ * (N.G1 g0 y₂ - N.G1 g0 y₁) :=
    mul_le_mul_of_nonneg_left (by linarith) hμ.le
  linarith

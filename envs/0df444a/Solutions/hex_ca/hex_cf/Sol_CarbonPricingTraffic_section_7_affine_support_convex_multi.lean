-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_support_convex_multi
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:23:54.626432+00:00
-- url     : https://prove2.me/submissions/dd8ebd34-c15d-478c-912d-cafd0ca830e3

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : J → N.Path → ℝ) (x₁ x₂ : N.Flow)
    (l₁ l₂ : J → ℝ) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let c : (J → ℝ) → N.Flow → N.Flow := fun l => Inst.pricedCost τ (Inst.constExt g0) l
    x₁ ∈ N.WE τ (Inst.constExt g0) l₁ → x₂ ∈ N.WE τ (Inst.constExt g0) l₂ →
    (∀ ip : N.Path, (∀ q : N.P ip.1, c l₁ x₁ ip ≤ c l₁ x₁ ⟨ip.1, q⟩) ↔
      (∀ q : N.P ip.1, c l₂ x₂ ip ≤ c l₂ x₂ ⟨ip.1, q⟩)) →
    ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      μ • x₁ + (1 - μ) • x₂ ∈ N.WE τ (Inst.constExt g0) (μ • l₁ + (1 - μ) • l₂) ∧
      ∀ ip : N.Path,
        (∀ q : N.P ip.1, c (μ • l₁ + (1 - μ) • l₂) (μ • x₁ + (1 - μ) • x₂) ip ≤
            c (μ • l₁ + (1 - μ) • l₂) (μ • x₁ + (1 - μ) • x₂) ⟨ip.1, q⟩) ↔
          (∀ q : N.P ip.1, c l₁ x₁ ip ≤ c l₁ x₁ ⟨ip.1, q⟩) := by
  intro τ c hx₁ hx₂ hS μ hμ0 hμ1
  have hμ' : 0 ≤ 1 - μ := by linarith
  obtain ⟨⟨h0₁, hd₁⟩, hw₁⟩ := hx₁
  obtain ⟨⟨h0₂, hd₂⟩, hw₂⟩ := hx₂
  have hc : ∀ (l : J → ℝ) (x : N.Flow) (ip : N.Path),
      c l x ip = ∑ q, A ip q * x q + b ip + ∑ j, l j * g0 j ip := by
    intro l x ip
    simp only [c, Inst.pricedCost, Inst.constExt]
    rfl
  have hcomb : ∀ ip : N.Path,
      c (μ • l₁ + (1 - μ) • l₂) (μ • x₁ + (1 - μ) • x₂) ip =
        μ * c l₁ x₁ ip + (1 - μ) * c l₂ x₂ ip := by
    intro ip
    rw [hc, hc, hc]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e1 : ∑ q, A ip q * (μ * x₁ q + (1 - μ) * x₂ q) =
        μ * ∑ q, A ip q * x₁ q + (1 - μ) * ∑ q, A ip q * x₂ q := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    have e2 : ∑ j, (μ * l₁ j + (1 - μ) * l₂ j) * g0 j ip =
        μ * ∑ j, l₁ j * g0 j ip + (1 - μ) * ∑ j, l₂ j * g0 j ip := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2]; ring
  -- paths used by either flow are tight at both prices
  have tight1 : ∀ (i : N.I) (p : N.P i), (0 < x₁ ⟨i, p⟩ ∨ 0 < x₂ ⟨i, p⟩) →
      (∀ q : N.P i, c l₁ x₁ ⟨i, p⟩ ≤ c l₁ x₁ ⟨i, q⟩) := by
    intro i p hp
    rcases hp with h | h
    · exact fun q => hw₁ i p q h
    · exact (hS ⟨i, p⟩).2 (fun q => hw₂ i p q h)
  have support : ∀ ip : N.Path,
      (∀ q : N.P ip.1, c (μ • l₁ + (1 - μ) • l₂) (μ • x₁ + (1 - μ) • x₂) ip ≤
          c (μ • l₁ + (1 - μ) • l₂) (μ • x₁ + (1 - μ) • x₂) ⟨ip.1, q⟩) ↔
        (∀ q : N.P ip.1, c l₁ x₁ ip ≤ c l₁ x₁ ⟨ip.1, q⟩) := by
    rintro ⟨i, p⟩
    simp only [hcomb]
    constructor
    · intro h q
      obtain ⟨q₀, -, hq₀⟩ := Finset.exists_min_image Finset.univ
        (fun q : N.P i => c l₁ x₁ ⟨i, q⟩) Finset.univ_nonempty
      have hq₀S : ∀ r : N.P i, c l₁ x₁ ⟨i, q₀⟩ ≤ c l₁ x₁ ⟨i, r⟩ :=
        fun r => hq₀ r (Finset.mem_univ r)
      have hq₀S2 := (hS ⟨i, q₀⟩).1 hq₀S
      by_contra hnot
      push Not at hnot
      have hp1 : c l₁ x₁ ⟨i, q₀⟩ < c l₁ x₁ ⟨i, p⟩ := lt_of_le_of_lt (hq₀S q) hnot
      have hp2 : c l₂ x₂ ⟨i, q₀⟩ < c l₂ x₂ ⟨i, p⟩ := by
        by_contra hc2
        push Not at hc2
        have hpS1 := (hS ⟨i, p⟩).2 (fun r => le_trans hc2 (hq₀S2 r))
        exact absurd (hpS1 q) (not_le.2 hnot)
      have := h q₀
      rcases hμ0.lt_or_eq with hpos | hzero
      · nlinarith [mul_lt_mul_of_pos_left hp1 hpos, mul_le_mul_of_nonneg_left hp2.le hμ']
      · rw [← hzero] at this
        nlinarith
    · intro h q
      have h2 := (hS ⟨i, p⟩).1 h
      nlinarith [mul_le_mul_of_nonneg_left (h q) hμ0, mul_le_mul_of_nonneg_left (h2 q) hμ']
  refine ⟨⟨⟨fun ip => ?_, fun i => ?_⟩, fun i p q hp => ?_⟩, support⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hμ0 (h0₁ ip)) (mul_nonneg hμ' (h0₂ ip))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hd₁ i, hd₂ i]
    ring
  · have hp' : 0 < x₁ ⟨i, p⟩ ∨ 0 < x₂ ⟨i, p⟩ := by
      by_contra hn
      push Not at hn
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp
      nlinarith [mul_le_mul_of_nonneg_left hn.1 hμ0, mul_le_mul_of_nonneg_left hn.2 hμ']
    exact (support ⟨i, p⟩).2 (tight1 i p hp') q

-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_heterogeneous_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:18:10.991283+00:00
-- url     : https://prove2.me/submissions/638955b1-f312-46cd-ade3-4eefb3a19552

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_39.hex_26.Thm_CarbonPricingTraffic_lemma_4_1_monotone_costs

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (e : N.Path → ℝ) (he : ∀ ip, 0 ≤ e ip) (α : N.I → ℝ) (a b : ℝ) (ha : 0 < a)
    (hα : ∀ i, a ≤ α i ∧ α i ≤ b) (l₁ l₂ : ℝ) (hl : l₁ < l₂) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE1 τ (fun ip => α ip.1 * e ip) l₁)
    (hx₂ : x₂ ∈ N.WE1 τ (fun ip => α ip.1 * e ip) l₂) :
    N.G1 (fun ip => α ip.1 * e ip) x₂ ≤ N.G1 (fun ip => α ip.1 * e ip) x₁ ∧
      a * N.G1 e x₂ ≤ b * N.G1 e x₁ := by
  have hG : N.G1 (fun ip => α ip.1 * e ip) x₂ ≤ N.G1 (fun ip => α ip.1 * e ip) x₁ :=
    (lemma_4_1_monotone_costs N τ hmon (fun (_ : Unit) => fun ip => α ip.1 * e ip)
      (fun _ => l₁) (fun _ => l₂) x₁ x₂ hx₁ hx₂).2.2 () (fun k hk => absurd rfl hk) hl
  refine ⟨hG, ?_⟩
  have h2 : a * N.G1 e x₂ ≤ N.G1 (fun ip => α ip.1 * e ip) x₂ := by
    unfold Inst.G1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ip _ => ?_
    have := mul_nonneg (he ip) (hx₂.1.1 ip)
    have h := (hα ip.1).1
    nlinarith
  have h1 : N.G1 (fun ip => α ip.1 * e ip) x₁ ≤ b * N.G1 e x₁ := by
    unfold Inst.G1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ip _ => ?_
    have := mul_nonneg (he ip) (hx₁.1.1 ip)
    have h := (hα ip.1).2
    nlinarith
  linarith

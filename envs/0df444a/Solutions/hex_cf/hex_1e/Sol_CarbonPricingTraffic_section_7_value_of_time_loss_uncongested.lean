-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_value_of_time_loss_uncongested
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:55:07.994057+00:00
-- url     : https://prove2.me/submissions/1d95a80b-33d5-4014-aff0-1aa12725ad69

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution {I R : Type} [Fintype I] [Fintype R]
    [Nonempty R] (d : I → ℝ) (hd : ∀ i, 0 < d i) (α : I → ℝ) (hα : ∀ i, 0 < α i)
    (T e : R → ℝ) (he : ∀ r, 0 ≤ e r) :
    let N : Inst := { I := I, P := fun _ => R, d := d, d_pos := hd }
    ∀ lam : ℝ, 0 ≤ lam →
      ∀ x ∈ N.WE1 (fun _ ip => T ip.2) (fun ip => e ip.2 / α ip.1) lam,
      ∀ y ∈ N.WE1 (fun _ ip => T ip.2) (fun ip => e ip.2 / α ip.1) 0,
      ∀ i k : I, ∀ r r₀ s s₀ : R, 0 < x ⟨i, r⟩ → 0 < y ⟨i, r₀⟩ → 0 < x ⟨k, s⟩ →
        0 < y ⟨k, s₀⟩ →
        (0 ≤ (α i * T r + lam * e r) - α i * T r₀ ∧
          (α i * T r + lam * e r) - α i * T r₀ ≤ lam * e r₀) ∧
        (α k ≤ α i →
          (α k * T s + lam * e s) - α k * T s₀ ≤ (α i * T r + lam * e r) - α i * T r₀ ∧
          ((α i * T r + lam * e r) - α i * T r₀) / α i ≤
            ((α k * T s + lam * e s) - α k * T s₀) / α k) := by
  intro N lam hlam x hx y hy i k r r₀ s s₀ hr hr₀ hs hs₀
  obtain ⟨-, hwx⟩ := hx
  obtain ⟨-, hwy⟩ := hy
  have hc : ∀ (l : ℝ) (z : N.Flow) (a : I) (q : R), Inst.pricedCost (fun _ ip => T ip.2)
      (N.single (fun ip => e ip.2 / α ip.1)) (fun _ => l) z ⟨a, q⟩ = T q + l * (e q / α a) := by
    intro l z a q
    simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton]
  -- Wardrop inequalities
  have wx : ∀ (a : I) (p q : R), 0 < x ⟨a, p⟩ → T p + lam * (e p / α a) ≤ T q + lam * (e q / α a) := by
    intro a p q hp
    have h := hwx a p q hp
    change Inst.pricedCost _ _ _ x ⟨a, p⟩ ≤ Inst.pricedCost _ _ _ x ⟨a, q⟩ at h
    rwa [hc, hc] at h
  have wy : ∀ (a : I) (p q : R), 0 < y ⟨a, p⟩ → T p ≤ T q := by
    intro a p q hp
    have h := hwy a p q hp
    change Inst.pricedCost _ _ _ y ⟨a, p⟩ ≤ Inst.pricedCost _ _ _ y ⟨a, q⟩ at h
    rw [hc, hc] at h
    simpa using h
  have f : ∀ (a : ℝ) (q : R), 0 < a → a * (T q + lam * (e q / a)) = a * T q + lam * e q := by
    intro a q ha
    field_simp
  have mx : ∀ (a : I) (p q : R), 0 < x ⟨a, p⟩ → α a * T p + lam * e p ≤ α a * T q + lam * e q := by
    intro a p q hp
    have := mul_le_mul_of_nonneg_left (wx a p q hp) (hα a).le
    rwa [f _ _ (hα a), f _ _ (hα a)] at this
  have hαi := hα i
  have hαk := hα k
  have hTr : T r₀ ≤ T r := wy i r₀ r hr₀
  have hT0 : T s₀ = T r₀ := le_antisymm (wy k s₀ r₀ hs₀) (wy i r₀ s₀ hr₀)
  refine ⟨⟨?_, ?_⟩, fun hki => ⟨?_, ?_⟩⟩
  · nlinarith [mul_nonneg hlam (he r), mul_le_mul_of_nonneg_left hTr hαi.le]
  · have := mx i r r₀ hr; linarith
  · have h1 := mx k s r hs
    rw [hT0]
    nlinarith [mul_le_mul_of_nonneg_right hki (by linarith : (0 : ℝ) ≤ T r - T r₀)]
  · -- time-equivalent losses
    have e1 : ((α i * T r + lam * e r) - α i * T r₀) / α i = T r + lam * (e r / α i) - T r₀ := by
      field_simp
    have e2 : ((α k * T s + lam * e s) - α k * T s₀) / α k = T s + lam * (e s / α k) - T s₀ := by
      field_simp
    rw [e1, e2, hT0]
    have h1 := wx i r s hr
    have h2 : lam * (e s / α i) ≤ lam * (e s / α k) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (he s) hαk hki) hlam
    linarith

-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_equilibrium_set_constant_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:00:16.634246+00:00
-- url     : https://prove2.me/submissions/5d842e93-a256-4203-a1a3-e498cb10f483

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (g0 : N.Path → ℝ) :
    let m : N.I → ℝ := fun i => Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => g0 ⟨i, p⟩)
    (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → ∀ x ∈ N.WE1 τ g0 t₁, (∀ ip, 0 < x ip → g0 ip = m ip.1) →
      x ∈ N.WE1 τ g0 t₂) ∧
    (∀ M : ℝ, (∀ x ∈ N.feasible, ∀ ip, 0 ≤ τ x ip ∧ τ x ip ≤ M) →
      ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t, t₀ ≤ t → N.WE1 τ g0 t = N.WE1 τ g0 t₀) := by
  classical
  intro m
  have hm : ∀ ip : N.Path, m ip.1 ≤ g0 ip := fun ip => Finset.inf'_le _ (Finset.mem_univ ip.2)
  have hc : ∀ (l : ℝ) (x : N.Flow) (ip : N.Path),
      Inst.pricedCost τ (N.single g0) (fun _ => l) x ip = τ x ip + l * g0 ip := by
    intro l x ip
    simp [Inst.pricedCost, Inst.single]
  have hW : ∀ (l : ℝ) (x : N.Flow), x ∈ N.WE1 τ g0 l ↔ x ∈ N.feasible ∧
      ∀ (i : N.I) (p q : N.P i), 0 < x ⟨i, p⟩ →
        τ x ⟨i, p⟩ + l * g0 ⟨i, p⟩ ≤ τ x ⟨i, q⟩ + l * g0 ⟨i, q⟩ := by
    intro l x
    constructor
    · rintro ⟨hf, hw⟩
      exact ⟨hf, fun i p q hp => by have := hw i p q hp; rwa [hc, hc] at this⟩
    · rintro ⟨hf, hw⟩
      exact ⟨hf, fun i p q hp => by rw [hc, hc]; exact hw i p q hp⟩
  refine ⟨fun t₁ t₂ ht x hx hmin => ?_, fun M hM => ?_⟩
  · obtain ⟨hf, hw⟩ := (hW t₁ x).1 hx
    refine (hW t₂ x).2 ⟨hf, fun i p q hp => ?_⟩
    have h1 := hw i p q hp
    have h2 : g0 ⟨i, p⟩ = m i := hmin ⟨i, p⟩ hp
    have h3 : m i ≤ g0 ⟨i, q⟩ := hm ⟨i, q⟩
    have h4 : 0 ≤ (t₂ - t₁) * (g0 ⟨i, q⟩ - g0 ⟨i, p⟩) :=
      mul_nonneg (by linarith) (by rw [h2]; linarith)
    nlinarith
  · set D := Finset.univ.filter (fun ip : N.Path => m ip.1 < g0 ip)
    -- a positive lower bound on the externality gaps
    obtain ⟨δ, hδ, hgap⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ ip ∈ D, δ ≤ g0 ip - m ip.1 := by
      rcases D.eq_empty_or_nonempty with hD | hD
      · exact ⟨1, one_pos, fun ip hip => by rw [hD] at hip; exact absurd hip (Finset.notMem_empty _)⟩
      · refine ⟨D.inf' hD (fun ip => g0 ip - m ip.1), ?_, fun ip hip => Finset.inf'_le _ hip⟩
        rw [Finset.lt_inf'_iff]
        intro ip hip
        have := (Finset.mem_filter.1 hip).2
        linarith
    set t₀ := max 0 ((M + 1) / δ)
    have ht₀ : 0 ≤ t₀ := le_max_left _ _
    have hbig : ∀ t, t₀ ≤ t → M + 1 ≤ t * δ := by
      intro t ht
      have : (M + 1) / δ ≤ t := (le_max_right _ _).trans ht
      rwa [div_le_iff₀ hδ] at this
    -- above the threshold only minimum-externality paths are used
    have hmin : ∀ t, t₀ ≤ t → ∀ x ∈ N.WE1 τ g0 t, ∀ ip, 0 < x ip → g0 ip = m ip.1 := by
      intro t ht x hx ip hip
      by_contra hne
      have hlt : m ip.1 < g0 ip := lt_of_le_of_ne (hm ip) (Ne.symm hne)
      have hipD : ip ∈ D := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
      obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun p : N.P ip.1 => g0 ⟨ip.1, p⟩)
      have hw := ((hW t x).1 hx).2 ip.1 ip.2 q hip
      have hmq : g0 ⟨ip.1, q⟩ = m ip.1 := hq.symm
      rw [hmq] at hw
      have b1 := (hM x hx.1 ⟨ip.1, q⟩).2
      have b2 := (hM x hx.1 ip).1
      have ht0 : 0 ≤ t := ht₀.trans ht
      have := hgap ip hipD
      have h5 : t * δ ≤ t * (g0 ip - m ip.1) := mul_le_mul_of_nonneg_left this ht0
      have h6 := hbig t ht
      have e : ip = ⟨ip.1, ip.2⟩ := rfl
      rw [← e] at hw
      nlinarith
    -- any two prices above the threshold have the same equilibria
    have swap : ∀ t t', t₀ ≤ t → t₀ ≤ t' → ∀ x ∈ N.WE1 τ g0 t, x ∈ N.WE1 τ g0 t' := by
      intro t t' ht ht' x hx
      obtain ⟨hf, hw⟩ := (hW t x).1 hx
      refine (hW t' x).2 ⟨hf, fun i p q hp => ?_⟩
      have hp' : g0 ⟨i, p⟩ = m i := hmin t ht x hx ⟨i, p⟩ hp
      by_cases hq : m i < g0 ⟨i, q⟩
      · have hqD : (⟨i, q⟩ : N.Path) ∈ D := Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩
        have := hgap _ hqD
        have ht0' : 0 ≤ t' := ht₀.trans ht'
        have h5 : t' * δ ≤ t' * (g0 ⟨i, q⟩ - m i) := mul_le_mul_of_nonneg_left this ht0'
        have h6 := hbig t' ht'
        have b1 := (hM x hf ⟨i, p⟩).2
        have b2 := (hM x hf ⟨i, q⟩).1
        rw [hp']
        nlinarith
      · have hq' : g0 ⟨i, q⟩ = m i := le_antisymm (not_lt.1 hq) (hm ⟨i, q⟩)
        have := hw i p q hp
        rw [hp', hq'] at this ⊢
        linarith
    refine ⟨t₀, ht₀, fun t ht => Set.ext fun x => ⟨fun hx => swap t t₀ ht le_rfl x hx,
      fun hx => swap t₀ t le_rfl ht x hx⟩⟩

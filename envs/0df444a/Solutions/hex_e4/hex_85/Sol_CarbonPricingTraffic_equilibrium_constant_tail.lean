-- Prove2me | solution 1 for CarbonPricingTraffic.equilibrium_constant_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:22:55.277908+00:00
-- url     : https://prove2.me/submissions/4f2f80bb-cca3-4426-9824-ba54f6e26354

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Theorems.hex_8a.hex_fc.Thm_CarbonPricingTraffic_price_threshold_bound

namespace CarbonPricingTraffic.Tail

open PANetwork

variable {N : PANetwork}

theorem sum_sigma_ite (i' i : Fin N.nI) (q : N.SPath i) (ε : ℝ)
    (dec : ∀ a b : (Σ i, N.SPath i), Decidable (a = b)) :
    ∑ p' : N.SPath i', @ite _ ((⟨i', p'⟩ : Σ i, N.SPath i) = ⟨i, q⟩) (dec _ _) ε 0 =
      if i' = i then ε else 0 := by
  by_cases hi : i' = i
  · subst hi
    rw [if_pos rfl, Finset.sum_eq_single q]
    · exact if_pos rfl
    · intro b _ hb
      exact if_neg fun h => hb (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    · intro h; exact absurd (Finset.mem_univ q) h
  · rw [if_neg hi]
    exact Finset.sum_eq_zero fun p' _ => if_neg fun h => hi (Sigma.mk.inj_iff.1 h).1

/-- A flow of minimum total externality uses only minimum-externality paths. -/
theorem used_min_ext (hN : N.WellFormed) (x : N.PFlow) (hx : x ∈ (N.toInst hN).feasible)
    (hmin : ∀ y ∈ (N.toInst hN).feasible, N.Gx x ≤ N.Gx y) (i : Fin N.nI) (p q : N.SPath i)
    (hp : 0 < x ⟨i, p⟩) : N.pathExt ⟨i, p⟩ ≤ N.pathExt ⟨i, q⟩ := by
  classical
  obtain ⟨hx0, hxd⟩ : (∀ ip, 0 ≤ x ip) ∧ ∀ i', ∑ p' : N.SPath i', x ⟨i', p'⟩ = N.dem i' := id hx
  by_contra hlt
  push Not at hlt
  have hpq : p ≠ q := by rintro rfl; exact lt_irrefl _ hlt
  set ε := x ⟨i, p⟩ with hε
  let x' : N.PFlow := fun ip =>
    x ip + (if ip = ⟨i, q⟩ then ε else 0) - (if ip = ⟨i, p⟩ then ε else 0)
  have hfeas : x' ∈ (N.toInst hN).feasible := by
    show (∀ ip, 0 ≤ x' ip) ∧ ∀ i', ∑ p' : N.SPath i', x' ⟨i', p'⟩ = N.dem i'
    refine ⟨fun ip => ?_, fun i' => ?_⟩
    · simp only [x']
      by_cases h2 : ip = ⟨i, p⟩
      · have h1 : ip ≠ ⟨i, q⟩ := by
          rw [h2]; intro h'; exact hpq (eq_of_heq (Sigma.mk.inj_iff.1 h').2)
        rw [if_neg h1, if_pos h2, h2]; linarith
      · rw [if_neg h2]; have := hx0 ip; split_ifs <;> linarith
    · show ∑ p' : N.SPath i', (x ⟨i', p'⟩ + (if (⟨i', p'⟩ : Σ i, N.SPath i) = ⟨i, q⟩ then ε else 0) -
        (if (⟨i', p'⟩ : Σ i, N.SPath i) = ⟨i, p⟩ then ε else 0)) = N.dem i'
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hxd i', sum_sigma_ite i' i q ε,
        sum_sigma_ite i' i p ε]
      ring
  have hG : N.Gx x' = N.Gx x + ε * (N.pathExt ⟨i, q⟩ - N.pathExt ⟨i, p⟩) := by
    have : N.Gx x' = N.Gx x +
        (∑ ip : (Σ i : Fin N.nI, N.SPath i), if ip = ⟨i, q⟩ then N.pathExt ip * ε else 0) -
        (∑ ip : (Σ i : Fin N.nI, N.SPath i), if ip = ⟨i, p⟩ then N.pathExt ip * ε else 0) := by
      simp only [PANetwork.Gx, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ip _ => ?_
      simp only [x', mul_add, mul_sub, mul_ite, mul_zero]
    rw [this, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    ring
  have := hmin x' hfeas
  rw [hG] at this
  have : 0 < ε * (N.pathExt ⟨i, p⟩ - N.pathExt ⟨i, q⟩) := mul_pos hp (by linarith)
  linarith

theorem pricedCost_eq (hN : N.WellFormed) (t : ℝ) (x : N.PFlow) (ip : (N.toInst hN).Path) :
    Inst.pricedCost N.tau ((N.toInst hN).single N.pathExt) (fun _ => t) x ip =
      N.tau x ip + t * N.pathExt ip := by
  simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton]

/-- An equilibrium using only minimum-externality paths stays an equilibrium at every larger price. -/
theorem stable_above (hN : N.WellFormed) (t₀ t : ℝ) (ht : t₀ ≤ t) (x : N.PFlow)
    (hx : x ∈ N.WEq hN t₀)
    (hmin : ∀ (i : Fin N.nI) (p q : N.SPath i), 0 < x ⟨i, p⟩ → N.pathExt ⟨i, p⟩ ≤ N.pathExt ⟨i, q⟩) :
    x ∈ N.WEq hN t := by
  simp only [PANetwork.WEq, Inst.WE1, Inst.WE, Set.mem_setOf_eq, Inst.IsWardrop] at hx ⊢
  refine ⟨hx.1, fun i p q hp => ?_⟩
  have h0 := hx.2 i p q hp
  rw [pricedCost_eq, pricedCost_eq] at h0 ⊢
  have h1 := hmin i p q hp
  have h2 : 0 ≤ (t - t₀) * (N.pathExt ⟨i, q⟩ - N.pathExt ⟨i, p⟩) :=
    mul_nonneg (by linarith) (by linarith)
  change N.tau x ⟨i, p⟩ + t * N.pathExt ⟨i, p⟩ ≤ N.tau x ⟨i, q⟩ + t * N.pathExt ⟨i, q⟩
  change N.tau x ⟨i, p⟩ + t₀ * N.pathExt ⟨i, p⟩ ≤ N.tau x ⟨i, q⟩ + t₀ * N.pathExt ⟨i, q⟩ at h0
  nlinarith

end CarbonPricingTraffic.Tail

open CarbonPricingTraffic CarbonPricingTraffic.Tail in
theorem solution (N : PANetwork) (hN : N.WellFormed) (hint : ∀ e, ∃ n : ℤ, N.ext e = n)
    (t₀ : ℝ) (ht₀ : ∑ e, N.travelCost e (∑ i, N.dem i) < t₀) (x : N.PFlow)
    (hx : x ∈ N.WEq hN t₀) (t : ℝ) (ht : t₀ ≤ t) : x ∈ N.WEq hN t :=
  stable_above hN t₀ t ht x hx fun i p q hp =>
    used_min_ext hN x hx.1 (fun y hy => price_threshold_bound N hN hint t₀ ht₀ x hx y hy) i p q hp

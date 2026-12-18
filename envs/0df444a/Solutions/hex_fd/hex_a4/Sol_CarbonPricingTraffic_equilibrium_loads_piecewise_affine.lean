-- Prove2me | solution 1 for CarbonPricingTraffic.equilibrium_loads_piecewise_affine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:26:36.418942+00:00
-- url     : https://prove2.me/submissions/c40d26ae-c334-4e8b-8e99-a55003d7635c

import Mathlib
import Definitions.hex_6b.hex_16.Def_CarbonPricingTraffic_EdgeStatePoly
import Theorems.hex_cc.hex_48.Thm_CarbonPricingTraffic_lemma_5_3
import Theorems.hex_be.hex_f3.Thm_CarbonPricingTraffic_lemma_5_4_structure
import Theorems.hex_11.hex_4a.Thm_CarbonPricingTraffic_equilibrium_edge_loads_unique

namespace CarbonPricingTraffic.LPA

open PANetwork

theorem load_comb (N : PANetwork) (y₁ y₂ : N.PFlow) (θ : ℝ) (e : Fin N.nE) :
    N.load (θ • y₁ + (1 - θ) • y₂) e = θ * N.load y₁ e + (1 - θ) * N.load y₂ e := by
  simp only [PANetwork.load, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ip _ => ?_
  split_ifs <;> simp

/-- On a state interval the equilibrium loads are affine. -/
theorem affine_on (N : PANetwork) (hN : N.WellFormed) (ℓ : ℝ → Fin N.nE → ℝ)
    (hℓ : ∀ s, 0 ≤ s → ∃ y ∈ N.WEq hN s, ∀ e, N.load y e = ℓ s e)
    (S : Finset (Fin N.nI × Fin N.nE)) (L : Fin N.nE → Fin (N.K + 1)) (a b : ℝ)
    (ha : a ∈ N.stateInterval hN S L) (hb : b ∈ N.stateInterval hN S L) (θ : ℝ) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1) : ℓ (θ * a + (1 - θ) * b) = θ • ℓ a + (1 - θ) • ℓ b := by
  obtain ⟨hA, -, hC⟩ := lemma_5_4_structure N hN S L
  obtain ⟨y₁, π₁, hy₁P, hy₁W⟩ := hA a ha
  obtain ⟨y₂, π₂, hy₂P, hy₂W⟩ := hA b hb
  have ha0 : 0 ≤ a := hy₁P.2.1
  have hb0 : 0 ≤ b := hy₂P.2.1
  have hcomb := hC y₁ y₂ π₁ π₂ a b hy₁P hy₂P θ hθ₀ hθ₁
  have ht : 0 ≤ θ * a + (1 - θ) * b := by
    have : 0 ≤ 1 - θ := by linarith
    positivity
  obtain ⟨x, hx, hxl⟩ := hℓ _ ht
  obtain ⟨x₁, hx₁, hx₁l⟩ := hℓ a ha0
  obtain ⟨x₂, hx₂, hx₂l⟩ := hℓ b hb0
  have e0 := (equilibrium_edge_loads_unique N hN _ ht x _ hx hcomb).1
  have e1 := (equilibrium_edge_loads_unique N hN a ha0 x₁ y₁ hx₁ hy₁W).1
  have e2 := (equilibrium_edge_loads_unique N hN b hb0 x₂ y₂ hx₂ hy₂W).1
  funext e
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← hxl e, ← hx₁l e,
    ← hx₂l e, e0 e, e1 e, e2 e, load_comb]

end CarbonPricingTraffic.LPA

open CarbonPricingTraffic CarbonPricingTraffic.LPA in
theorem solution (N : PANetwork) (hN : N.WellFormed) (ℓ : ℝ → Fin N.nE → ℝ)
    (hℓ : ∀ s, 0 ≤ s → ∃ y ∈ N.WEq hN s, ∀ e, N.load y e = ℓ s e) :
    ∃ (m : ℕ) (I : Fin m → Set ℝ), m ≤ 2 ^ (N.nI * N.nE) * (N.K + 1) ^ N.nE ∧
      (∀ k, Convex ℝ (I k) ∧ IsClosed (I k) ∧ I k ⊆ Set.Ici 0) ∧
      Set.Ici 0 ⊆ ⋃ k, I k ∧
      ∀ k, ∀ a ∈ I k, ∀ b ∈ I k, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        ℓ (θ * a + (1 - θ) * b) = θ • ℓ a + (1 - θ) • ℓ b := by
  classical
  set T := Finset.univ.filter (fun st : Finset (Fin N.nI × Fin N.nE) × (Fin N.nE → Fin (N.K + 1)) =>
    ∃ s : ℝ, 0 ≤ s ∧ ∃ y ∈ N.WEq hN s, st = N.edgeState y s) with hT
  set f := T.equivFin.symm
  refine ⟨T.card, fun k => N.stateInterval hN (f k).1.1 (f k).1.2, ?_, fun k => ?_, ?_, ?_⟩
  · calc T.card ≤ (Finset.univ : Finset (Finset (Fin N.nI × Fin N.nE) ×
          (Fin N.nE → Fin (N.K + 1)))).card := Finset.card_le_univ _
      _ = _ := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun,
          Fintype.card_prod]
        simp only [Fintype.card_fin]
  · beta_reduce
    obtain ⟨s, hs, y, hy, hst⟩ := (Finset.mem_filter.1 (f k).2).2
    have hne : (N.stateInterval hN (f k).1.1 (f k).1.2).Nonempty := by
      obtain ⟨π, -, hπ⟩ := (lemma_5_3 N hN (f k).1.1 (f k).1.2).2.2 s hs y hy
      refine ⟨s, y, π, ?_⟩
      rw [hst]; exact hπ
    obtain ⟨lo, hlo, h⟩ := (lemma_5_4_structure N hN (f k).1.1 (f k).1.2).2.1 hne
    have hsub : N.stateInterval hN (f k).1.1 (f k).1.2 ⊆ Set.Ici 0 := by
      rintro t ⟨x, π, hz⟩; exact hz.2.1
    rcases h with h | ⟨hi, -, h⟩
    · rw [h] at hsub ⊢; exact ⟨convex_Ici lo, isClosed_Ici, hsub⟩
    · rw [h] at hsub ⊢; exact ⟨convex_Icc lo hi, isClosed_Icc, hsub⟩
  · intro s hs
    obtain ⟨y, hy, -⟩ := hℓ s hs
    obtain ⟨π, -, hπ⟩ := (lemma_5_3 N hN (N.activeSupport y s) (N.activeParts y)).2.2 s hs y hy
    have hmem : N.edgeState y s ∈ T := by
      rw [hT, Finset.mem_filter]; exact ⟨Finset.mem_univ _, s, hs, y, hy, rfl⟩
    refine Set.mem_iUnion.2 ⟨T.equivFin ⟨_, hmem⟩, ?_⟩
    simp only [f, Equiv.symm_apply_apply]
    exact ⟨y, π, hπ⟩
  · intro k a ha b hb θ h0 h1
    exact affine_on N hN ℓ hℓ _ _ a b ha hb θ h0 h1

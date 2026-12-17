-- Prove2me | solution 1 for BBMS2026.P_six_four
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T11:30:03.5086+00:00
-- url     : https://prove2.me/submissions/ed857423-4576-47ea-a0df-2ca4630b04dc

import Definitions.hex_40.hex_64.Def_BBMS2026_Defs
import Mathlib
set_option autoImplicit false

namespace BBMS2026

open Finset

/-- `σ` is compatible with the triple `X`: values `≤ 3` on `X`, values `≥ 2` off `X`. -/
def good (X : Finset (Fin 6)) (σ : Equiv.Perm (Fin 6)) : Prop :=
  (∀ i ∈ X, (σ i : ℕ) ≤ 3) ∧ (∀ i, i ∉ X → 2 ≤ (σ i : ℕ))

instance (X : Finset (Fin 6)) (σ : Equiv.Perm (Fin 6)) : Decidable (good X σ) := by
  unfold good; infer_instance

lemma good_dist {X : Finset (Fin 6)} {σ τ : Equiv.Perm (Fin 6)} (h1 : good X σ) (h2 : good X τ) :
    chebDist σ τ ≤ 3 := by
  unfold chebDist
  apply Finset.sup_le
  intro i _
  unfold Nat.dist
  by_cases hi : i ∈ X
  · have := h1.1 i hi
    have := h2.1 i hi
    omega
  · have := h1.2 i hi
    have := h2.2 i hi
    have := (σ i).isLt
    have := (τ i).isLt
    omega

lemma good_two (σ : Equiv.Perm (Fin 6)) :
    2 ≤ ((Finset.powersetCard 3 (Finset.univ : Finset (Fin 6))).filter (fun X => good X σ)).card := by
  set X1 : Finset (Fin 6) := Finset.image σ.symm {0, 1, 2} with hX1
  set X2 : Finset (Fin 6) := Finset.image σ.symm {0, 1, 3} with hX2
  have hc1 : X1.card = 3 := by
    rw [hX1, Finset.card_image_of_injective _ σ.symm.injective]; decide
  have hc2 : X2.card = 3 := by
    rw [hX2, Finset.card_image_of_injective _ σ.symm.injective]; decide
  have hne : X1 ≠ X2 := by
    intro h
    have : σ.symm 2 ∈ X2 := by rw [← h, hX1]; exact Finset.mem_image_of_mem _ (by decide)
    rw [hX2] at this
    obtain ⟨j, hj, hj2⟩ := Finset.mem_image.mp this
    have := σ.symm.injective hj2
    subst this
    revert hj; decide
  have g1 : good X1 σ := by
    constructor
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      simp only [Equiv.apply_symm_apply]
      have key : ∀ j ∈ ({0, 1, 2} : Finset (Fin 6)), (j : ℕ) ≤ 3 := by decide
      exact key j hj
    · intro i hi
      by_contra hlt
      apply hi
      rw [hX1]
      apply Finset.mem_image.mpr
      refine ⟨σ i, ?_, by simp⟩
      have : (σ i : ℕ) < 2 := by omega
      revert this; generalize σ i = v; revert v; decide
  have g2 : good X2 σ := by
    constructor
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      simp only [Equiv.apply_symm_apply]
      have key : ∀ j ∈ ({0, 1, 3} : Finset (Fin 6)), (j : ℕ) ≤ 3 := by decide
      exact key j hj
    · intro i hi
      by_contra hlt
      apply hi
      rw [hX2]
      apply Finset.mem_image.mpr
      refine ⟨σ i, ?_, by simp⟩
      have : (σ i : ℕ) < 2 := by omega
      revert this; generalize σ i = v; revert v; decide
  have hsub : ({X1, X2} : Finset (Finset (Fin 6))) ⊆
      (Finset.powersetCard 3 (Finset.univ : Finset (Fin 6))).filter (fun X => good X σ) := by
    intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl
    · simp [Finset.mem_powersetCard, hc1, g1]
    · simp [Finset.mem_powersetCard, hc2, g2]
  calc 2 = ({X1, X2} : Finset (Finset (Fin 6))).card := (Finset.card_pair hne).symm
    _ ≤ _ := Finset.card_le_card hsub

lemma upper (A : Finset (Equiv.Perm (Fin 6))) (hA : IsChebArray 4 A) : A.card ≤ 10 := by
  set S := Finset.powersetCard 3 (Finset.univ : Finset (Fin 6)) with hS
  have hS20 : S.card = 20 := by rw [hS, Finset.card_powersetCard]; decide
  have h1 : ∀ X ∈ S, (A.filter (good X)).card ≤ 1 := by
    intro X _
    apply Finset.card_le_one.mpr
    intro σ hσ τ hτ
    rw [Finset.mem_filter] at hσ hτ
    by_contra hne
    have := hA σ hσ.1 τ hτ.1 hne
    have := good_dist hσ.2 hτ.2
    omega
  have h2 : ∑ X ∈ S, (A.filter (good X)).card = ∑ σ ∈ A, (S.filter (fun X => good X σ)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h3 : ∑ σ ∈ A, 2 ≤ ∑ σ ∈ A, (S.filter (fun X => good X σ)).card :=
    Finset.sum_le_sum (fun σ _ => good_two σ)
  have h4 : ∑ X ∈ S, (A.filter (good X)).card ≤ ∑ X ∈ S, 1 := Finset.sum_le_sum h1
  simp only [Finset.sum_const, smul_eq_mul, mul_one, hS20] at h3 h4
  omega

def mk (f g : Fin 6 → Fin 6) (h1 : ∀ x, g (f x) = x) (h2 : ∀ x, f (g x) = x) :
    Equiv.Perm (Fin 6) := ⟨f, g, h1, h2⟩

def A10 : Finset (Equiv.Perm (Fin 6)) :=
  {mk ![0,1,2,3,4,5] ![0,1,2,3,4,5] (by decide) (by decide),
   mk ![5,0,4,1,3,2] ![1,3,5,4,2,0] (by decide) (by decide),
   mk ![4,1,0,2,5,3] ![2,1,3,5,0,4] (by decide) (by decide),
   mk ![5,3,0,2,1,4] ![2,4,3,1,5,0] (by decide) (by decide),
   mk ![4,5,1,2,3,0] ![5,2,3,4,0,1] (by decide) (by decide),
   mk ![3,4,5,1,2,0] ![5,3,4,0,1,2] (by decide) (by decide),
   mk ![3,0,4,5,2,1] ![1,5,4,0,2,3] (by decide) (by decide),
   mk ![1,5,3,0,2,4] ![3,0,4,2,5,1] (by decide) (by decide),
   mk ![1,3,2,4,0,5] ![4,0,2,1,3,5] (by decide) (by decide),
   mk ![0,4,3,5,2,1] ![0,5,4,2,1,3] (by decide) (by decide)}

set_option maxRecDepth 100000 in
lemma A10_cheb : IsChebArray 4 A10 := by
  unfold IsChebArray A10 mk chebDist
  decide

set_option maxRecDepth 100000 in
lemma A10_card : A10.card = 10 := by
  unfold A10 mk
  decide

theorem main : P 6 4 = 10 := by
  unfold P
  apply le_antisymm
  · apply csSup_le
    · exact ⟨10, A10, A10_cheb, A10_card⟩
    · rintro k ⟨A, hA, rfl⟩
      exact upper A hA
  · apply le_csSup
    · refine ⟨Nat.card (Equiv.Perm (Fin 6)), ?_⟩
      rintro k ⟨A, _, rfl⟩
      rw [Nat.card_eq_fintype_card]
      exact Finset.card_le_univ A
    · exact ⟨A10, A10_cheb, A10_card⟩

end BBMS2026

theorem solution : BBMS2026.P 6 4 = 10 := BBMS2026.main

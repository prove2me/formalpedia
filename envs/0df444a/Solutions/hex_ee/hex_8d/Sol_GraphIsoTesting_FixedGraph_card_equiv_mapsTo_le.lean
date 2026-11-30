-- Prove2me | solution 1 for GraphIsoTesting.FixedGraph.card_equiv_mapsTo_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:53:55.215424+00:00
-- url     : https://prove2.me/submissions/11772e97-8651-4e29-8996-cf44973815ff

import Mathlib

namespace GraphIsoTesting.FixedGraph

theorem spcount_desc_ineq (Q N : ℕ) (hQN : Q ≤ N) :
    ∀ p : ℕ, Q.descFactorial p * N ^ p ≤ Q ^ p * N.descFactorial p
  | 0 => by simp
  | p + 1 => by
    have ih := spcount_desc_ineq Q N hQN p
    have hstep : (Q - p) * N ≤ Q * (N - p) := by
      rcases le_or_gt p Q with h | h
      · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hQN
        simp only [Nat.add_sub_cancel_left]
        rw [show p + a + c - p = a + c by omega]
        nlinarith
      · rw [Nat.sub_eq_zero_of_le h.le]; simp
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc (Q - p) * Q.descFactorial p * (N ^ p * N)
        = ((Q - p) * N) * (Q.descFactorial p * N ^ p) := by ring
      _ ≤ (Q * (N - p)) * (Q ^ p * N.descFactorial p) := Nat.mul_le_mul hstep ih
      _ = Q ^ p * Q * ((N - p) * N.descFactorial p) := by ring

theorem spcount_card_le {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (P : Finset α) (Q : Finset β) (hc : Fintype.card α = Fintype.card β) :
    (Finset.univ.filter fun σ : α ≃ β => ∀ x ∈ P, σ x ∈ Q).card ≤
      (Fintype.card β - P.card).factorial * Q.card.descFactorial P.card := by
  set F := Finset.univ.filter fun σ : α ≃ β => ∀ x ∈ P, σ x ∈ Q
  let g : (α ≃ β) → (P → β) := fun σ x => σ x
  have h1 := Finset.card_le_mul_card_image F (Fintype.card β - P.card).factorial
    (f := g) ?_
  · refine h1.trans (Nat.mul_le_mul_left _ ?_)
    -- image count
    let S := Finset.univ.filter fun f : P → β => Function.Injective f ∧ ∀ x, f x ∈ Q
    have hsub : F.image g ⊆ S := by
      intro f hf
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hf
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun x y hxy => Subtype.ext (σ.injective hxy), fun x => hσ x x.2⟩
    refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
    have e : {f : P → β // Function.Injective f ∧ ∀ x, f x ∈ Q} ≃ (P ↪ Q) :=
      { toFun := fun f => ⟨fun x => ⟨f.1 x, f.2.2 x⟩, fun x y h => f.2.1 (congrArg Subtype.val h)⟩
        invFun := fun e => ⟨fun x => (e x : β), fun x y h => e.injective (Subtype.ext h),
          fun x => (e x).2⟩
        left_inv := fun f => rfl
        right_inv := fun e => rfl }
    have := Fintype.card_congr e
    rw [Fintype.card_embedding_eq] at this
    simp only [Fintype.card_coe] at this
    rw [← this, Fintype.card_subtype]
  · intro f hf
    obtain ⟨σ0, hσ0, rfl⟩ := Finset.mem_image.mp hf
    let T := {x : α // x ∉ P}
    have hT : Fintype.card T = Fintype.card β - P.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hc]
    rw [← hT, ← Fintype.card_perm]
    let φ : (α ≃ β) → Equiv.Perm T := fun σ =>
      if h : ∀ x : α, (σ.trans σ0.symm) x ∉ P ↔ x ∉ P then
        Equiv.Perm.subtypePerm (σ.trans σ0.symm : Equiv.Perm α) h else 1
    have hfib : ∀ σ ∈ F.filter (fun σ => g σ = g σ0), ∀ x ∈ P, σ x = σ0 x := by
      intro σ hσ x hx
      simp only [Finset.mem_filter] at hσ
      exact congrFun hσ.2 ⟨x, hx⟩
    have hfix : ∀ σ ∈ F.filter (fun σ => g σ = g σ0),
        ∀ x : α, (σ.trans σ0.symm) x ∉ P ↔ x ∉ P := by
      intro σ hσ x
      rw [iff_comm]
      constructor
      · intro hx hy
        have := hfib σ hσ _ hy
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at this
        exact hx (σ.injective this ▸ hy)
      · intro hy hx
        apply hy
        simp only [Equiv.trans_apply, hfib σ hσ x hx, Equiv.symm_apply_apply]
        exact hx
    calc (F.filter fun σ => g σ = g σ0).card
        ≤ (Finset.univ : Finset (Equiv.Perm T)).card := by
          apply Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
          intro σ hσ τ hτ hst
          have hσ' := Finset.mem_coe.mp hσ
          have hτ' := Finset.mem_coe.mp hτ
          simp only [φ, dif_pos (hfix σ hσ'), dif_pos (hfix τ hτ')] at hst
          ext x
          by_cases hx : x ∈ P
          · rw [hfib σ hσ' x hx, hfib τ hτ' x hx]
          · have := congrArg (fun π : Equiv.Perm T => (π ⟨x, hx⟩ : α)) hst
            exact σ0.symm.injective this
      _ = Fintype.card (Equiv.Perm T) := Finset.card_univ

theorem spcount_main {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (P : Finset α) (Q : Finset β) :
    (Finset.univ.filter fun σ : α ≃ β => ∀ x ∈ P, σ x ∈ Q).card * (Fintype.card β) ^ P.card ≤
      Q.card ^ P.card * (Fintype.card β).factorial := by
  by_cases hc : Fintype.card α = Fintype.card β
  · have hp : P.card ≤ Fintype.card β := hc ▸ Finset.card_le_univ P
    have hq : Q.card ≤ Fintype.card β := Finset.card_le_univ Q
    have h1 := spcount_card_le P Q hc
    have h2 := spcount_desc_ineq Q.card (Fintype.card β) hq P.card
    rw [← Nat.factorial_mul_descFactorial hp]
    calc _ ≤ (Fintype.card β - P.card).factorial * Q.card.descFactorial P.card *
          Fintype.card β ^ P.card := Nat.mul_le_mul_right _ h1
      _ = (Fintype.card β - P.card).factorial * (Q.card.descFactorial P.card *
          Fintype.card β ^ P.card) := by ring
      _ ≤ (Fintype.card β - P.card).factorial * (Q.card ^ P.card *
          (Fintype.card β).descFactorial P.card) := Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  · have : (Finset.univ.filter fun σ : α ≃ β => ∀ x ∈ P, σ x ∈ Q) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _
      exact absurd (Fintype.card_congr σ) hc
    simp [this]

end GraphIsoTesting.FixedGraph

open GraphIsoTesting.FixedGraph

theorem solution {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (P : Finset α) (Q : Finset β) :
    (Finset.univ.filter fun σ : α ≃ β => ∀ x ∈ P, σ x ∈ Q).card * (Fintype.card β) ^ P.card ≤
      Q.card ^ P.card * (Fintype.card β).factorial :=
  spcount_main P Q

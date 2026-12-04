-- Prove2me | solution 1 for ConstrainedDirSep.STSep.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:05:33.436688+00:00
-- url     : https://prove2.me/submissions/7774ddc1-d76d-4c1c-896c-6e2e3e737c4b

import Mathlib
import Definitions.hex_cb.hex_62.Def_ForestBackdoorFPT_IsDegenerate

namespace ConstrainedDirSepL44

open Classical

def IsCh {V : Type*} [LinearOrder V] (C : Set (V × V)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, (x.1 ≤ y.1 ∧ x.2 ≤ y.2) ∨ (y.1 ≤ x.1 ∧ y.2 ≤ x.2)

/-- A chain meets `A × B` in at most `|A| + |B|` points. -/
lemma chain_card {V : Type*} [LinearOrder V] (C : Set (V × V)) (hC : IsCh C)
    (A B : Finset V) : ((A ×ˢ B).filter (· ∈ C)).card ≤ A.card + B.card := by
  let f : V × V → ℕ := fun p => (A.filter (· < p.1)).card + (B.filter (· < p.2)).card
  have hmono : ∀ p q : V × V, p.1 ≤ q.1 → p.2 ≤ q.2 → f p ≤ f q := by
    intro p q h1 h2
    apply add_le_add
    · exact Finset.card_le_card (Finset.monotone_filter_right _ fun a _ ha => lt_of_lt_of_le ha h1)
    · exact Finset.card_le_card (Finset.monotone_filter_right _ fun a _ ha => lt_of_lt_of_le ha h2)
  have hstrict : ∀ p q : V × V, p.1 ∈ A → p.2 ∈ B → p.1 ≤ q.1 → p.2 ≤ q.2 → p ≠ q → f p < f q := by
    intro p q hpA hpB h1 h2 hne
    rcases lt_or_eq_of_le h1 with h1 | h1
    · apply add_lt_add_of_lt_of_le
      · apply Finset.card_lt_card
        refine ⟨Finset.monotone_filter_right _ fun a _ ha => lt_trans ha h1, ?_⟩
        intro hsub
        have := hsub (Finset.mem_filter.2 ⟨hpA, h1⟩)
        simp at this
      · exact Finset.card_le_card (Finset.monotone_filter_right _ fun a _ ha => lt_of_lt_of_le ha h2)
    · have h2' : p.2 < q.2 := lt_of_le_of_ne h2 (fun h => hne (Prod.ext h1 h))
      apply add_lt_add_of_le_of_lt
      · exact Finset.card_le_card (Finset.monotone_filter_right _ fun a _ ha => lt_of_lt_of_le ha h1.le)
      · apply Finset.card_lt_card
        refine ⟨Finset.monotone_filter_right _ fun a _ ha => lt_trans ha h2', ?_⟩
        intro hsub
        have := hsub (Finset.mem_filter.2 ⟨hpB, h2'⟩)
        simp at this
  have hle : ∀ p ∈ (A ×ˢ B).filter (· ∈ C), f p < A.card + B.card := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    apply add_lt_add_of_lt_of_le
    · apply Finset.card_lt_card
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro hsub
      have := hsub hp.1.1
      simp at this
    · exact Finset.card_le_card (Finset.filter_subset _ _)
  calc ((A ×ˢ B).filter (· ∈ C)).card ≤ (Finset.range (A.card + B.card)).card := by
        apply Finset.card_le_card_of_injOn f
        · intro p hp; simpa using hle p hp
        · intro p hp q hq hpq
          by_contra hne
          simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hp hq
          rcases hC p hp.2 q hq.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd hpq (ne_of_lt (hstrict p q hp.1.1 hp.1.2 h1 h2 hne))
          · exact absurd hpq.symm (ne_of_lt (hstrict q p hq.1.1 hq.1.2 h1 h2 (Ne.symm hne)))
    _ = A.card + B.card := Finset.card_range _


lemma pair_bound {V : Type*} [LinearOrder V] {r : ℕ} (J : SimpleGraph V) (part : V → Fin r)
    (i j : Fin r) (A B : Finset V) (C₁ C₂ : Set (V × V)) (h₁ : IsCh C₁) (h₂ : IsCh C₂)
    (hA : ∀ u ∈ A, part u = i) (hB : ∀ v ∈ B, part v = j)
    (hcov : ∀ u v : V, part u = i → part v = j → J.Adj u v → (u, v) ∈ C₁ ∨ (u, v) ∈ C₂) :
    ((A ×ˢ B).filter (fun p => J.Adj p.1 p.2)).card ≤ 2 * (A.card + B.card) := by
  calc ((A ×ˢ B).filter (fun p => J.Adj p.1 p.2)).card
      ≤ ((A ×ˢ B).filter (· ∈ C₁) ∪ (A ×ˢ B).filter (· ∈ C₂)).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union] at hp ⊢
        rcases hcov p.1 p.2 (hA _ hp.1.1) (hB _ hp.1.2) hp.2 with h | h
        · exact Or.inl ⟨hp.1, h⟩
        · exact Or.inr ⟨hp.1, h⟩
    _ ≤ ((A ×ˢ B).filter (· ∈ C₁)).card + ((A ×ˢ B).filter (· ∈ C₂)).card :=
        Finset.card_union_le _ _
    _ ≤ (A.card + B.card) + (A.card + B.card) :=
        add_le_add (chain_card C₁ h₁ A B) (chain_card C₂ h₂ A B)
    _ = 2 * (A.card + B.card) := by ring

lemma swap_ch {V : Type*} [LinearOrder V] (C : Set (V × V)) (h : IsCh C) :
    IsCh (Prod.swap ⁻¹' C) := by
  intro x hx y hy
  rcases h _ hx _ hy with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨b, a⟩
  · exact Or.inr ⟨b, a⟩

end ConstrainedDirSepL44

open Classical ConstrainedDirSepL44 in
theorem solution {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] (r : ℕ)
    (J : SimpleGraph V) (part : V → Fin r)
    (hpart : ∀ u v : V, J.Adj u v → part u ≠ part v)
    (hchains : ∀ i j : Fin r, i < j → ∃ C₁ C₂ : Set (V × V),
      (∀ x ∈ C₁, ∀ y ∈ C₁, (x.1 ≤ y.1 ∧ x.2 ≤ y.2) ∨ (y.1 ≤ x.1 ∧ y.2 ≤ x.2)) ∧
      (∀ x ∈ C₂, ∀ y ∈ C₂, (x.1 ≤ y.1 ∧ x.2 ≤ y.2) ∨ (y.1 ≤ x.1 ∧ y.2 ≤ x.2)) ∧
      ∀ u v : V, part u = i → part v = j → J.Adj u v → (u, v) ∈ C₁ ∨ (u, v) ∈ C₂) :
    ForestBackdoorFPT.IsDegenerate J (4 * (r - 1)) := by
  intro S hS
  have hr : 1 ≤ r := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact Nat.one_le_iff_ne_zero.2 (fun h => (h ▸ part v).elim0)
  set P : Fin r → Finset V := fun i => S.filter (fun v => part v = i) with hP
  set X : Fin r → Fin r → ℕ :=
    fun i j => ((P i ×ˢ P j).filter (fun p => J.Adj p.1 p.2)).card with hX
  -- every ordered pair of distinct parts carries at most 2(|P i| + |P j|) edges
  have hpair : ∀ i j, i ≠ j → X i j ≤ 2 * ((P i).card + (P j).card) := by
    intro i j hij
    have hA : ∀ u ∈ P i, part u = i := fun u hu => (Finset.mem_filter.1 hu).2
    have hB : ∀ v ∈ P j, part v = j := fun v hv => (Finset.mem_filter.1 hv).2
    rcases lt_or_gt_of_ne hij with h | h
    · obtain ⟨C₁, C₂, h₁, h₂, hc⟩ := hchains i j h
      exact pair_bound J part i j _ _ C₁ C₂ h₁ h₂ hA hB hc
    · obtain ⟨C₁, C₂, h₁, h₂, hc⟩ := hchains j i h
      refine pair_bound J part i j _ _ _ _ (swap_ch C₁ h₁) (swap_ch C₂ h₂) hA hB ?_
      intro u v hu hv huv
      exact hc v u hv hu huv.symm
  have hdiag : ∀ i, X i i = 0 := by
    intro i
    simp only [hX, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_product, hP,
      Finset.mem_filter]
    intro p hp hadj
    exact hpart _ _ hadj (hp.1.2.trans hp.2.2.symm)
  -- the degree sum is the sum of the X i j
  have hsum : ∑ v ∈ S, (S.filter (J.Adj v)).card = ∑ i, ∑ j, X i j := by
    have e1 : ∀ v, (S.filter (J.Adj v)).card = ∑ w ∈ S, if J.Adj v w then 1 else 0 :=
      fun v => Finset.card_filter _ _
    have e2 : ∀ i j, X i j = ∑ v ∈ P i, ∑ w ∈ P j, if J.Adj v w then 1 else 0 := by
      intro i j
      show ((P i ×ˢ P j).filter (fun p => J.Adj p.1 p.2)).card = _
      rw [Finset.card_filter, Finset.sum_product]
    have fib : ∀ g : V → ℕ, ∑ i, ∑ v ∈ P i, g v = ∑ v ∈ S, g v := fun g =>
      Finset.sum_fiberwise S part g
    calc ∑ v ∈ S, (S.filter (J.Adj v)).card
        = ∑ v ∈ S, ∑ w ∈ S, (if J.Adj v w then 1 else 0) := Finset.sum_congr rfl fun v _ => e1 v
      _ = ∑ i, ∑ v ∈ P i, ∑ j, ∑ w ∈ P j, (if J.Adj v w then 1 else 0) := by
          rw [fib]; apply Finset.sum_congr rfl; intro v _; rw [fib]
      _ = ∑ i, ∑ j, ∑ v ∈ P i, ∑ w ∈ P j, (if J.Adj v w then 1 else 0) := by
          apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, X i j := by simp_rw [e2]
  have hcardS : ∑ i, (P i).card = S.card := (Finset.card_eq_sum_card_fiberwise (by simp)).symm
  have hT : ∀ i, ∑ j ∈ Finset.univ.erase i, (P j).card + (P i).card = S.card := by
    intro i; rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), hcardS]
  have hbound : ∑ i, ∑ j, X i j ≤ 4 * (r - 1) * S.card := by
    calc ∑ i, ∑ j, X i j = ∑ i, ∑ j ∈ Finset.univ.erase i, X i j := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_erase _ (hdiag i)]
      _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, 2 * ((P i).card + (P j).card) := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro j hj
          exact hpair i j (Finset.ne_of_mem_erase hj).symm
      _ = ∑ i, 2 * ((r - 1) * (P i).card + ∑ j ∈ Finset.univ.erase i, (P j).card) := by
          apply Finset.sum_congr rfl; intro i _
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
      _ = 4 * (r - 1) * S.card := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hcardS]
          have h1 : ∑ i, (∑ j ∈ Finset.univ.erase i, (P j).card + (P i).card) = r * S.card := by
            simp [hT]
          rw [Finset.sum_add_distrib, hcardS] at h1
          obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
          simp only [Nat.add_sub_cancel] at h1 ⊢
          nlinarith
  by_contra hcon
  push Not at hcon
  have hlt := Finset.sum_lt_sum_of_nonempty hS hcon
  rw [Finset.sum_const, smul_eq_mul, hsum] at hlt
  nlinarith

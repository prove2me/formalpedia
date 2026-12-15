-- Prove2me | solution 1 for LosslessQLTC.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:50:07.662369+00:00
-- url     : https://prove2.me/submissions/e353eca3-ea03-41d9-abde-29253e16ee19

import Mathlib
import Definitions.hex_6d.hex_24.Def_LosslessQLTC_Heavy

open LosslessQLTC

namespace L4

variable {k r : ℕ} (X : SquareComplex k) (f : Level X r → ZMod 2) (γ : ℕ → ℝ)

lemma up_card {x y : X.Vtx} (h : X.up x y) : (X.type y).card = (X.type x).card + 1 := by
  obtain ⟨i, hi, he⟩ := X.up_type h
  rw [he, Finset.card_insert_of_notMem hi]

lemma mem_Ch {u v : X.Vtx} : u ∈ Ch X f γ v ↔ u ∈ heavy X f γ ∧ X.up u v := by
  unfold Ch; simp

lemma terOf_terminal {v : X.Vtx} (h : v ∈ terminals X f γ) : terOf X f γ v = {v} := by
  unfold terOf
  cases (X.type v).card <;> simp [terAux, h]

lemma not_terminal_of_Ch {c u : X.Vtx} (h : c ∈ Ch X f γ u) : u ∉ terminals X f γ := by
  intro ht
  unfold terminals at ht
  rw [Finset.mem_filter] at ht
  rw [ht.2] at h
  simp at h

lemma terOf_nonterminal {v : X.Vtx} (h : v ∉ terminals X f γ) (hne : (Ch X f γ v).Nonempty) :
    terOf X f γ v = (Ch X f γ v).biUnion (terOf X f γ) := by
  obtain ⟨c, hc⟩ := hne
  have hl := up_card X ((mem_Ch X f γ).1 hc).2
  have h1 : terOf X f γ v = terAux X f γ ((X.type c).card + 1) v := by
    unfold terOf; rw [hl]
  rw [h1]
  simp only [terAux, if_neg h]
  refine Finset.biUnion_congr rfl fun u hu => ?_
  have hl' := up_card X ((mem_Ch X f γ).1 hu).2
  unfold terOf
  have : (X.type u).card = (X.type c).card := by omega
  rw [this]

lemma terOf_subset {c u : X.Vtx} (hc : c ∈ Ch X f γ u) : terOf X f γ c ⊆ terOf X f γ u := by
  rw [terOf_nonterminal X f γ (not_terminal_of_Ch X f γ hc) ⟨c, hc⟩]
  exact Finset.subset_biUnion_of_mem _ hc

lemma Ch_nonempty_of {u : X.Vtx} (hu : u ∈ heavy X f γ) (ht : u ∉ terminals X f γ) :
    (Ch X f γ u).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro he
  exact ht (by unfold terminals; rw [Finset.mem_filter]; exact ⟨hu, he⟩)

lemma terOf_nonempty : ∀ n : ℕ, ∀ u : X.Vtx, (X.type u).card = n → u ∈ heavy X f γ →
    (terOf X f γ u).Nonempty := by
  intro n
  induction n with
  | zero =>
    intro u hn hu
    by_cases ht : u ∈ terminals X f γ
    · rw [terOf_terminal X f γ ht]; exact Finset.singleton_nonempty u
    · obtain ⟨c, hc⟩ := Ch_nonempty_of X f γ hu ht
      have := up_card X ((mem_Ch X f γ).1 hc).2
      omega
  | succ n ih =>
    intro u hn hu
    by_cases ht : u ∈ terminals X f γ
    · rw [terOf_terminal X f γ ht]; exact Finset.singleton_nonempty u
    · obtain ⟨c, hc⟩ := Ch_nonempty_of X f γ hu ht
      have := up_card X ((mem_Ch X f γ).1 hc).2
      obtain ⟨t, ht'⟩ := ih c (by omega) ((mem_Ch X f γ).1 hc).1
      exact ⟨t, terOf_subset X f γ hc ht'⟩

noncomputable def SameS (a : X.Vtx) (S : Finset X.Vtx) : ℝ :=
  ∑ J ∈ Finset.powersetCard ((X.type a).card - 1) Finset.univ,
    max ((((S.filter fun u => X.type u = J).card : ℝ)) - 1) 0

open scoped Classical in
noncomputable def LightSet (a : X.Vtx) (S : Finset X.Vtx) : Finset (Finset X.Vtx) :=
  (Finset.univ : Finset (Finset X.Vtx)).filter fun Q =>
    ∃ b b' c, Q = {a, b, b', c} ∧ X.Square a b b' c ∧ b ∈ S ∧ b' ∈ S ∧
      c ∉ heavy X f γ

lemma SameS_nonneg (a : X.Vtx) (S : Finset X.Vtx) : 0 ≤ SameS X a S :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

lemma SameS_mono (a : X.Vtx) {S T : Finset X.Vtx} (h : S ⊆ T) : SameS X a S ≤ SameS X a T := by
  unfold SameS
  refine Finset.sum_le_sum fun J _ => ?_
  exact max_le_max (sub_le_sub_right
    (Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset_filter _ h))) 1) le_rfl

lemma LightSet_mono (a : X.Vtx) {S T : Finset X.Vtx} (h : S ⊆ T) :
    LightSet X f γ a S ⊆ LightSet X f γ a T := by
  intro Q hQ
  unfold LightSet at hQ ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
  obtain ⟨b1, b2, c, h1, h2, h3, h4, h5⟩ := hQ
  exact ⟨b1, b2, c, h1, h2, h h3, h h4, h5⟩

lemma key (a : X.Vtx) : ∀ S : Finset X.Vtx, S ⊆ Ch X f γ a → S.Nonempty →
    ((S.biUnion (terOf X f γ)).card : ℝ) + S.card ≤
      1 + SameS X a S + ((LightSet X f γ a S).card : ℝ) +
        ∑ u ∈ S, ((terOf X f γ u).card : ℝ) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ h; exact absurd h (by simp)
  | insert b S hb ih =>
    intro hsub hne
    have hbCh : b ∈ Ch X f γ a := hsub (Finset.mem_insert_self b S)
    have hSsub : S ⊆ Ch X f γ a := fun x hx => hsub (Finset.mem_insert_of_mem hx)
    have hba : X.up b a := ((mem_Ch X f γ).1 hbCh).2
    have hsn := SameS_nonneg X a (insert b S)
    have hln : (0 : ℝ) ≤ ((LightSet X f γ a (insert b S)).card : ℝ) := Nat.cast_nonneg _
    rw [Finset.biUnion_insert, Finset.sum_insert hb, Finset.card_insert_of_notMem hb]
    push_cast
    by_cases hS : S.Nonempty
    · have ih' := ih hSsub hS
      have hU : (((terOf X f γ b ∪ S.biUnion (terOf X f γ)).card : ℕ) : ℝ) ≤
          ((terOf X f γ b).card : ℝ) + ((S.biUnion (terOf X f γ)).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
      have hm1 := SameS_mono X a (Finset.subset_insert b S)
      have hm2 : ((LightSet X f γ a S).card : ℝ) ≤ ((LightSet X f γ a (insert b S)).card : ℝ) :=
        Nat.cast_le.2 (Finset.card_le_card (LightSet_mono X f γ a (Finset.subset_insert b S)))
      by_cases h0 : ∃ b' ∈ S, X.type b' = X.type b
      · -- same type: Same increases
        obtain ⟨b', hb', hty⟩ := h0
        have hJ : X.type b ∈ Finset.powersetCard ((X.type a).card - 1)
            (Finset.univ : Finset (Fin k)) := by
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          have := up_card X hba; omega
        have hinc : SameS X a S + 1 ≤ SameS X a (insert b S) := by
          unfold SameS
          rw [← Finset.add_sum_erase _ _ hJ, ← Finset.add_sum_erase _ _ hJ]
          have h1 : ∑ J ∈ (Finset.powersetCard ((X.type a).card - 1)
                (Finset.univ : Finset (Fin k))).erase (X.type b),
              max ((((S.filter fun u => X.type u = J).card : ℝ)) - 1) 0 ≤
              ∑ J ∈ (Finset.powersetCard ((X.type a).card - 1)
                (Finset.univ : Finset (Fin k))).erase (X.type b),
              max (((((insert b S).filter fun u => X.type u = J).card : ℝ)) - 1) 0 :=
            Finset.sum_le_sum fun J _ => max_le_max (sub_le_sub_right
              (Nat.cast_le.2 (Finset.card_le_card
                (Finset.filter_subset_filter _ (Finset.subset_insert b S)))) 1) le_rfl
          have hc : ((insert b S).filter fun u => X.type u = X.type b).card =
              (S.filter fun u => X.type u = X.type b).card + 1 := by
            rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem]
            intro hmem; exact hb (Finset.mem_filter.1 hmem).1
          have hpos : 1 ≤ (S.filter fun u => X.type u = X.type b).card :=
            Finset.card_pos.2 ⟨b', Finset.mem_filter.2 ⟨hb', hty⟩⟩
          have hpos' : (1 : ℝ) ≤ ((S.filter fun u => X.type u = X.type b).card : ℝ) := by
            exact_mod_cast hpos
          rw [hc]
          push_cast
          rw [max_eq_left (by linarith), max_eq_left (by linarith)]
          linarith
        linarith
      · push_neg at h0
        by_cases h1 : ∃ b' ∈ S, ∃ c, X.Square a b b' c ∧ c ∈ heavy X f γ
        · obtain ⟨b', hb', c, hsq, hc⟩ := h1
          obtain ⟨hcb, hcb', _, _⟩ := X.square_up hsq
          have hc1 : c ∈ Ch X f γ b := (mem_Ch X f γ).2 ⟨hc, hcb⟩
          have hc2 : c ∈ Ch X f γ b' := (mem_Ch X f γ).2 ⟨hc, hcb'⟩
          obtain ⟨t, ht⟩ := terOf_nonempty X f γ _ c rfl hc
          have ht1 : t ∈ terOf X f γ b := terOf_subset X f γ hc1 ht
          have ht2 : t ∈ S.biUnion (terOf X f γ) :=
            Finset.mem_biUnion.2 ⟨b', hb', terOf_subset X f γ hc2 ht⟩
          have hi : 1 ≤ (terOf X f γ b ∩ S.biUnion (terOf X f γ)).card :=
            Finset.card_pos.2 ⟨t, Finset.mem_inter.2 ⟨ht1, ht2⟩⟩
          have hui := Finset.card_union_add_card_inter (terOf X f γ b) (S.biUnion (terOf X f γ))
          have hU' : (((terOf X f γ b ∪ S.biUnion (terOf X f γ)).card : ℕ) : ℝ) + 1 ≤
              ((terOf X f γ b).card : ℝ) + ((S.biUnion (terOf X f γ)).card : ℝ) := by
            exact_mod_cast (by omega : (terOf X f γ b ∪ S.biUnion (terOf X f γ)).card + 1 ≤
              (terOf X f γ b).card + (S.biUnion (terOf X f γ)).card)
          linarith
        · push_neg at h1
          obtain ⟨b', hb'⟩ := hS
          have hb'a : X.up b' a := ((mem_Ch X f γ).1 (hSsub hb')).2
          have hne' : X.type b ≠ X.type b' := fun h => h0 b' hb' h.symm
          obtain ⟨c, hsq, _⟩ := X.complete_top hba hb'a hne'
          have hcl : c ∉ heavy X f γ := h1 b' hb' c hsq
          have hin : ({a, b, b', c} : Finset X.Vtx) ∈ LightSet X f γ a (insert b S) := by
            unfold LightSet
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨b, b', c, rfl, hsq, Finset.mem_insert_self b S,
              Finset.mem_insert_of_mem hb', hcl⟩
          have hnotin : ({a, b, b', c} : Finset X.Vtx) ∉ LightSet X f γ a S := by
            intro hQ
            unfold LightSet at hQ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
            obtain ⟨b1, b2, c1, hQe, hsq1, hb1, hb2, _⟩ := hQ
            have hbm : b ∈ ({a, b1, b2, c1} : Finset X.Vtx) := by
              rw [← hQe]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hbm
            obtain ⟨hc1b1, _, hb1a, _⟩ := X.square_up hsq1
            have e1 := up_card X hba
            have e2 := up_card X hc1b1
            have e3 := up_card X hb1a
            rcases hbm with h | h | h | h
            · rw [h] at e1; omega
            · exact hb (h ▸ hb1)
            · exact hb (h ▸ hb2)
            · rw [h] at e1; omega
          have hlt : (LightSet X f γ a S).card < (LightSet X f γ a (insert b S)).card :=
            Finset.card_lt_card ((Finset.ssubset_iff_of_subset
              (LightSet_mono X f γ a (Finset.subset_insert b S))).2 ⟨_, hin, hnotin⟩)
          have hlt' : ((LightSet X f γ a S).card : ℝ) + 1 ≤
              ((LightSet X f γ a (insert b S)).card : ℝ) := by exact_mod_cast hlt
          linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      simp only [Finset.biUnion_empty, Finset.union_empty, Finset.sum_empty, Finset.card_empty]
      push_cast
      linarith

lemma same_nonneg (a : X.Vtx) : 0 ≤ same X f γ a := by
  unfold same
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ => le_max_right _ _

lemma light_nonneg (a : X.Vtx) : 0 ≤ light X f γ a := by
  unfold light; exact Nat.cast_nonneg _

lemma lemma43 (a : X.Vtx) (ha : a ∈ heavy X f γ) :
    excess X f γ a ≤ same X f γ a + light X f γ a + ∑ x ∈ Ch X f γ a, excess X f γ x := by
  by_cases ht : a ∈ terminals X f γ
  · have hCh : Ch X f γ a = ∅ := by
      unfold terminals at ht; exact (Finset.mem_filter.1 ht).2
    have h1 := same_nonneg X f γ a
    have h2 := light_nonneg X f γ a
    unfold excess
    rw [terOf_terminal X f γ ht, hCh]
    simp
    linarith
  · have hne := Ch_nonempty_of X f γ ha ht
    have hk := key X f γ a (Ch X f γ a) (Finset.Subset.refl _) hne
    obtain ⟨c, hc⟩ := hne
    have hl := up_card X ((mem_Ch X f γ).1 hc).2
    have hs : same X f γ a = SameS X a (Ch X f γ a) := by
      unfold same SameS
      rw [if_neg (by omega)]
    have hli : light X f γ a = ((LightSet X f γ a (Ch X f γ a)).card : ℝ) := rfl
    have hsum : ∑ x ∈ Ch X f γ a, excess X f γ x =
        ∑ x ∈ Ch X f γ a, ((terOf X f γ x).card : ℝ) - ((Ch X f γ a).card : ℝ) := by
      unfold excess
      rw [Finset.sum_sub_distrib]
      simp
    have he : excess X f γ a = (((Ch X f γ a).biUnion (terOf X f γ)).card : ℝ) - 1 := by
      unfold excess
      rw [terOf_nonterminal X f γ ht ⟨c, hc⟩]
    rw [he, hs, hli, hsum]
    linarith

end L4

theorem solution {k r : ℕ} (X : SquareComplex k) (hr : r < k) (f : Level X r → ZMod 2)
    (γ : ℕ → ℝ) (hγ : IsThresholds k r γ) (a : X.Vtx) (ha : a ∈ heavy X f γ) :
    excess X f γ a ≤ same X f γ a + light X f γ a + ∑ x ∈ Ch X f γ a, excess X f γ x :=
  L4.lemma43 X f γ a ha

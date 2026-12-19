-- Prove2me | solution 1 for AxiomaticProportionality.corollary_6_pjr_swaps_monotone_refines_ejr_plus
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:38:54.289429+00:00
-- url     : https://prove2.me/submissions/45b9b0f6-e812-4e54-acb9-176e892ac8bc

import Mathlib
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_de.hex_f9.Def_AxiomaticProportionality_JRNotions

open AxiomaticProportionality

theorem P4AP3_gw (I : Instance) (A' : Fin I.n → Finset ℕ) (h : ∀ i, A' i ⊆ I.C)
    (W : Finset ℕ) (N' : Finset (Fin I.n)) :
    (I.withProfile A' h).groupWinners W N' = N'.biUnion (fun i => A' i ∩ W) := rfl

theorem P4AP3_ca (I : Instance) (A' : Fin I.n → Finset ℕ) (h : ∀ i, A' i ⊆ I.C)
    (N' : Finset (Fin I.n)) :
    (I.withProfile A' h).commonApprovals N' = I.C.filter (fun c => ∀ i ∈ N', c ∈ A' i) := rfl

theorem P4AP3_sup (I : Instance) (A' : Fin I.n → Finset ℕ) (h : ∀ i, A' i ⊆ I.C)
    (N' : Finset (Fin I.n)) (c : ℕ) (hc : ∀ i ∈ N', c ∈ A' i) :
    N' ⊆ (I.withProfile A' h).supporters c := by
  have e : (I.withProfile A' h).supporters c = Finset.univ.filter (fun i : Fin I.n => c ∈ A' i) :=
    rfl
  rw [e]
  intro i hi
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hc i hi⟩

theorem P4AP3_main (f : ProportionalityNotion) (hf : Refines f PJR) (hm : Monotonicity f) :
    Refines f PJRPlus := by
  intro I W hW
  have hc := f.sel_committee I W hW
  refine ⟨hc, ?_⟩
  intro ℓ h1 h2 c hcW N' hN hL
  by_contra hlt
  push Not at hlt
  set G := I.groupWinners W N' with hGdef
  have hGW : G ⊆ W := by
    intro x hx
    obtain ⟨i, _, hx⟩ := Finset.mem_biUnion.1 hx
    exact (Finset.mem_inter.1 hx).2
  have hcA : ∀ i ∈ N', c ∈ I.A i := fun i hi => (Finset.mem_filter.1 (hN hi)).2
  let A' : Fin I.n → Finset ℕ := fun i => if i ∈ N' then I.A i ∪ G else I.A i
  have hA' : ∀ i, A' i ⊆ I.C := by
    intro i
    by_cases hi : i ∈ N'
    · simp only [A', if_pos hi]
      exact Finset.union_subset (I.A_subset i) (hGW.trans hc.1)
    · simp only [A', if_neg hi]
      exact I.A_subset i
  have hmono : ∀ i, I.A i ⊆ A' i ∧ A' i \ I.A i ⊆ W := by
    intro i
    by_cases hi : i ∈ N'
    · simp only [A', if_pos hi]
      refine ⟨Finset.subset_union_left, ?_⟩
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_union] at hx
      rcases hx.1 with h | h
      · exact absurd h hx.2
      · exact hGW h
    · simp only [A', if_neg hi]
      simp
  have hW' := hf _ (hm I W hW A' hA' hmono)
  have hcG : c ∉ G := fun h => (Finset.mem_sdiff.1 hcW).2 (hGW h)
  have hcoh : insert c G ⊆ (I.withProfile A' hA').commonApprovals N' := by
    rw [P4AP3_ca]
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · refine Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hcW).1, fun i hi => ?_⟩
      simp only [A', if_pos hi]
      exact Finset.mem_union_left _ (hcA i hi)
    · refine Finset.mem_filter.2 ⟨hc.1 (hGW hx), fun i hi => ?_⟩
      simp only [A', if_pos hi]
      exact Finset.mem_union_right _ hx
  have hgw : (I.withProfile A' hA').groupWinners W N' ⊆ G := by
    rw [P4AP3_gw]
    intro x hx
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.1 hx
    simp only [A', if_pos hi] at hx
    rw [Finset.mem_inter, Finset.mem_union] at hx
    rcases hx.1 with h | h
    · exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_inter.2 ⟨h, hx.2⟩⟩
    · exact h
  have hlarge : (I.withProfile A' hA').IsLarge (G.card + 1) N' := by
    have : I.IsLarge ℓ N' := hL
    unfold Instance.IsLarge at this ⊢
    show (G.card + 1) * I.n ≤ I.k * N'.card
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) this
  have hcoh' : (I.withProfile A' hA').IsCohesive (G.card + 1) N' := by
    unfold Instance.IsCohesive
    have := Finset.card_le_card hcoh
    rw [Finset.card_insert_of_notMem hcG] at this
    exact this
  have := hW'.2 (G.card + 1) (by omega) (by show G.card + 1 ≤ I.k; omega) N' hlarge hcoh'
  have := Finset.card_le_card hgw
  omega

theorem P4AP5_main (f : ProportionalityNotion) (hf : Refines f PJRPlus)
    (hs : IndependenceOfApprovalSwaps f) : Refines f EJRPlus := by
  intro I W hW
  have hc := f.sel_committee I W hW
  refine ⟨hc, ?_⟩
  intro ℓ h1 h2 c hcW N' hN hL
  by_contra hlt
  push Not at hlt
  have hcA : ∀ i ∈ N', c ∈ I.A i := fun i hi => (Finset.mem_filter.1 (hN hi)).2
  obtain ⟨S, hSW, hScard⟩ := Finset.exists_subset_card_eq (s := W) (n := ℓ - 1)
    (by rw [hc.2]; omega)
  have hsub : ∀ i, ∃ T ⊆ S, i ∈ N' → T.card = (I.A i ∩ W).card := by
    intro i
    by_cases hi : i ∈ N'
    · obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (s := S) (n := (I.A i ∩ W).card)
        (by have := hlt i hi; omega)
      exact ⟨T, hT, fun _ => hTc⟩
    · exact ⟨∅, Finset.empty_subset _, fun h => absurd h hi⟩
  choose T hTS hTc using hsub
  let A' : Fin I.n → Finset ℕ := fun i => if i ∈ N' then (I.A i \ W) ∪ T i else I.A i
  have hA' : ∀ i, A' i ⊆ I.C := by
    intro i
    by_cases hi : i ∈ N'
    · simp only [A', if_pos hi]
      exact Finset.union_subset ((Finset.sdiff_subset).trans (I.A_subset i))
        ((hTS i).trans (hSW.trans hc.1))
    · simp only [A', if_neg hi]
      exact I.A_subset i
  have hTW : ∀ i, T i ⊆ W := fun i => (hTS i).trans hSW
  have hswap : ∀ i, A' i \ W = I.A i \ W ∧ (A' i ∩ W).card = (I.A i ∩ W).card := by
    intro i
    by_cases hi : i ∈ N'
    · simp only [A', if_pos hi]
      constructor
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hx⟩
          · exact h
          · exact absurd (hTW i h) hx
        · rintro ⟨h, hx⟩
          exact ⟨Or.inl ⟨h, hx⟩, hx⟩
      · have : ((I.A i \ W) ∪ T i) ∩ W = T i := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro ⟨h | h, hx⟩
            · exact absurd hx h.2
            · exact h
          · intro h
            exact ⟨Or.inr h, hTW i h⟩
        rw [this, hTc i hi]
    · simp [A', if_neg hi]
  have hW' := hf _ (hs I W hW A' hA' hswap)
  have hsup : N' ⊆ (I.withProfile A' hA').supporters c := by
    apply P4AP3_sup
    intro i hi
    simp only [A', if_pos hi]
    exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hcA i hi, (Finset.mem_sdiff.1 hcW).2⟩)
  have := hW'.2 ℓ h1 h2 c hcW N' hsup hL
  have hgw : (I.withProfile A' hA').groupWinners W N' ⊆ S := by
    rw [P4AP3_gw]
    intro x hx
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.1 hx
    simp only [A', if_pos hi] at hx
    rw [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hx
    rcases hx.1 with h | h
    · exact absurd hx.2 h.2
    · exact hTS i h
  have := Finset.card_le_card hgw
  omega

theorem solution (f : ProportionalityNotion)
    (hf : Refines f PJR) (hs : IndependenceOfApprovalSwaps f) (hm : Monotonicity f) :
    Refines f EJRPlus :=
  P4AP5_main f (P4AP3_main f hf hm) hs

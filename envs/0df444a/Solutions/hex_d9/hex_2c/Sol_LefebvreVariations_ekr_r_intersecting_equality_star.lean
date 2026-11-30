-- Prove2me | solution 1 for LefebvreVariations.ekr_r_intersecting_equality_star
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T09:49:34.089842+00:00
-- url     : https://prove2.me/submissions/fc5a91da-d942-4e02-8e93-6d015f6d6da1

import Mathlib

open Finset

private lemma card_star_family (n k t : ℕ) (R : Finset (Fin n)) (hR : #R = t) (htk : t ≤ k) :
    #(((univ : Finset (Fin n)).powersetCard k).filter (fun A => R ⊆ A)) = (n - t).choose (k - t) := by
  have hbij : #(((univ : Finset (Fin n)).powersetCard k).filter (fun A => R ⊆ A)) =
      #((univ \ R).powersetCard (k - t)) := by
    refine (Finset.card_bij (fun B _ => R ∪ B) ?_ ?_ ?_).symm
    · intro B hB
      rw [mem_powersetCard] at hB
      rcases hB with ⟨hBsub, hBcard⟩
      have hdisj : Disjoint R B := Finset.disjoint_left.mpr fun x hxR hxB =>
        (mem_sdiff.mp (hBsub hxB)).2 hxR
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨subset_univ _, ?_⟩, subset_union_left⟩
      rw [card_union_of_disjoint hdisj, hR, hBcard]
      omega
    · intro B₁ hB₁ B₂ hB₂ heq
      rw [mem_powersetCard] at hB₁ hB₂
      have h1 : (R ∪ B₁) \ R = B₁ := by
        ext x
        simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hxR | hxB, hxnot⟩
          · exact absurd hxR hxnot
          · exact hxB
        · intro hxB
          exact ⟨Or.inr hxB, (mem_sdiff.mp (hB₁.1 hxB)).2⟩
      have h2 : (R ∪ B₂) \ R = B₂ := by
        ext x
        simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hxR | hxB, hxnot⟩
          · exact absurd hxR hxnot
          · exact hxB
        · intro hxB
          exact ⟨Or.inr hxB, (mem_sdiff.mp (hB₂.1 hxB)).2⟩
      rw [← h1, ← h2, heq]
    · intro A hA
      rw [mem_filter, mem_powersetCard] at hA
      rcases hA with ⟨⟨_, hAcard⟩, hRA⟩
      refine ⟨A \ R, mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ A) Subset.rfl, ?_⟩,
        union_sdiff_of_subset hRA⟩
      have hsum := Finset.card_sdiff_add_card_eq_card hRA
      omega
  rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR]

private lemma ekr_nonstar_strict_lt (k r : ℕ) (_hr : 1 ≤ r) (hrk : r < k) (n : ℕ)
    (hn : n > k + (k - r) * (k.choose r) * k)
    (𝓕 : Finset (Finset (Fin n)))
    (hsub : 𝓕 ⊆ (univ : Finset (Fin n)).powersetCard k)
    (hint : ∀ A ∈ 𝓕, ∀ B ∈ 𝓕, r ≤ #(A ∩ B))
    (hnonstar : ∀ R : Finset (Fin n), #R = r → ∃ B ∈ 𝓕, ¬ (R ⊆ B)) :
    #𝓕 < (n - r).choose (k - r) := by
  by_cases hne : 𝓕.Nonempty
  · obtain ⟨A₀, hA₀⟩ := hne
    have hA₀_card : #A₀ = k := (mem_powersetCard.mp (hsub hA₀)).2
    have hcov : 𝓕 ⊆ (A₀.powersetCard r).biUnion (fun R => 𝓕.filter (fun A => R ⊆ A)) := by
      intro A hA
      obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq (hint A hA A₀ hA₀)
      refine mem_biUnion.mpr ⟨R, mem_powersetCard.mpr ⟨hRsub.trans inter_subset_right, hRcard⟩,
        mem_filter.mpr ⟨hA, hRsub.trans inter_subset_left⟩⟩
    have hfiber : ∀ R ∈ A₀.powersetCard r,
        #(𝓕.filter (fun A => R ⊆ A)) ≤ k * (n - (r + 1)).choose (k - (r + 1)) := by
      intro R hR
      rw [mem_powersetCard] at hR
      rcases hR with ⟨_, hRcard⟩
      obtain ⟨B, hB, hnotRB⟩ := hnonstar R hRcard
      have hB_card : #B = k := (mem_powersetCard.mp (hsub hB)).2
      have hcov_R : 𝓕.filter (fun A => R ⊆ A) ⊆
          (B \ R).biUnion (fun x =>
            ((univ : Finset (Fin n)).powersetCard k).filter (fun A => insert x R ⊆ A)) := by
        intro A hA
        rw [mem_filter] at hA
        rcases hA with ⟨hA𝓕, hRA⟩
        have hlt_inter : #(R ∩ B) < r := by
          have hss : R ∩ B ⊂ R := Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun heq =>
            hnotRB (heq ▸ inter_subset_right)⟩
          linarith [Finset.card_lt_card hss]
        have hAB_ge : r ≤ #(A ∩ B) := hint A hA𝓕 B hB
        have hdiff_ne : ((A ∩ B) \ (R ∩ B)).Nonempty := by
          rw [← Finset.card_pos]
          have hsub_int : R ∩ B ⊆ A ∩ B := inter_subset_inter_right hRA
          have := Finset.card_sdiff_add_card_eq_card hsub_int
          omega
        obtain ⟨x, hx⟩ := hdiff_ne
        rw [mem_sdiff, mem_inter, mem_inter] at hx
        rcases hx with ⟨⟨hxA, hxB⟩, hxnot⟩
        have hxnotR : x ∉ R := fun hxR => hxnot ⟨hxR, hxB⟩
        refine mem_biUnion.mpr ⟨x, mem_sdiff.mpr ⟨hxB, hxnotR⟩, ?_⟩
        rw [mem_filter]
        exact ⟨hsub hA𝓕, insert_subset hxA hRA⟩
      have hsum_R : #(𝓕.filter (fun A => R ⊆ A)) ≤
          ∑ x ∈ B \ R, #(((univ : Finset (Fin n)).powersetCard k).filter (fun A => insert x R ⊆ A)) :=
        (card_le_card hcov_R).trans card_biUnion_le
      have hterm : ∀ x ∈ B \ R,
          #(((univ : Finset (Fin n)).powersetCard k).filter (fun A => insert x R ⊆ A)) =
            (n - (r + 1)).choose (k - (r + 1)) := by
        intro x hx
        have hxnotR : x ∉ R := (mem_sdiff.mp hx).2
        exact card_star_family n k (r + 1) (insert x R)
          (by rw [card_insert_of_notMem hxnotR, hRcard]) (by omega)
      calc #(𝓕.filter (fun A => R ⊆ A))
          ≤ ∑ _x ∈ B \ R, (n - (r + 1)).choose (k - (r + 1)) := by
            rw [Finset.sum_congr rfl hterm] at hsum_R; exact hsum_R
        _ = #(B \ R) * (n - (r + 1)).choose (k - (r + 1)) := by simp
        _ ≤ k * (n - (r + 1)).choose (k - (r + 1)) :=
            Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hB_card.le)
    have hle_prod : #𝓕 ≤ (k.choose r) * (k * (n - (r + 1)).choose (k - (r + 1))) := by
      calc #𝓕 ≤ ∑ R ∈ A₀.powersetCard r, #(𝓕.filter (fun A => R ⊆ A)) :=
            (card_le_card hcov).trans card_biUnion_le
        _ ≤ ∑ _R ∈ A₀.powersetCard r, (k * (n - (r + 1)).choose (k - (r + 1))) :=
            Finset.sum_le_sum fun R hR => hfiber R hR
        _ = #(A₀.powersetCard r) * (k * (n - (r + 1)).choose (k - (r + 1))) := by simp
        _ = (k.choose r) * (k * (n - (r + 1)).choose (k - (r + 1))) := by
            rw [card_powersetCard, hA₀_card]
    have habs : (k - r) * (n - r).choose (k - r) = (n - r) * (n - (r + 1)).choose (k - (r + 1)) := by
      have hm : n - r = (n - (r + 1)) + 1 := by omega
      have hj : k - r = (k - (r + 1)) + 1 := by omega
      rw [hm, hj, mul_comm (k - (r + 1) + 1), ← Nat.add_one_mul_choose_eq (n - (r + 1)) (k - (r + 1))]
    have hch_pos : 0 < (n - (r + 1)).choose (k - (r + 1)) := Nat.choose_pos (by omega)
    have hmul_lt : (k - r) * #𝓕 < (k - r) * (n - r).choose (k - r) := by
      calc (k - r) * #𝓕
          ≤ (k - r) * ((k.choose r) * (k * (n - (r + 1)).choose (k - (r + 1)))) :=
            Nat.mul_le_mul_left _ hle_prod
        _ = ((k - r) * (k.choose r) * k) * (n - (r + 1)).choose (k - (r + 1)) := by ring
        _ < (n - r) * (n - (r + 1)).choose (k - (r + 1)) :=
            Nat.mul_lt_mul_of_pos_right (by omega) hch_pos
        _ = (k - r) * (n - r).choose (k - r) := habs.symm
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp only [card_empty]
    exact Nat.choose_pos (by omega)

theorem solution (k r : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k) :
    ∃ n₀ : ℕ, ∀ n > n₀, ∀ 𝓕 : Finset (Finset (Fin n)),
      𝓕 ⊆ (univ : Finset (Fin n)).powersetCard k →
      (∀ A ∈ 𝓕, ∀ B ∈ 𝓕, r ≤ #(A ∩ B)) →
      #𝓕 = (n - r).choose (k - r) →
        ∃ R : Finset (Fin n), #R = r ∧
          𝓕 = ((univ : Finset (Fin n)).powersetCard k).filter (fun A => R ⊆ A) := by
  by_cases heq : r = k
  · subst heq
    refine ⟨r, fun n _ 𝓕 hsub hint hcard => ?_⟩
    rw [Nat.sub_self, Nat.choose_zero_right] at hcard
    obtain ⟨R, hRmem⟩ := Finset.card_pos.mp (by omega : 0 < #𝓕)
    have hRcard : #R = r := (mem_powersetCard.mp (hsub hRmem)).2
    refine ⟨R, hRcard, ?_⟩
    have hstar_card : #(((univ : Finset (Fin n)).powersetCard r).filter (fun A => R ⊆ A)) = 1 := by
      rw [card_star_family n r r R hRcard le_rfl, Nat.sub_self, Nat.choose_zero_right]
    refine Finset.eq_of_subset_of_card_le ?_ (by omega)
    intro A hA
    have hAcard : #A = r := (mem_powersetCard.mp (hsub hA)).2
    have hAR := hint A hA R hRmem
    have h1 : A ∩ R = A := Finset.eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2 : A ∩ R = R := Finset.eq_of_subset_of_card_le inter_subset_right (by omega)
    rw [mem_filter]
    exact ⟨hsub hA, by rw [← h1, h2]⟩
  · have hrk' : r < k := lt_of_le_of_ne hrk heq
    refine ⟨k + (k - r) * (k.choose r) * k, fun n hn 𝓕 hsub hint hcard => ?_⟩
    by_cases hstar : ∃ R : Finset (Fin n), #R = r ∧ ∀ A ∈ 𝓕, R ⊆ A
    · obtain ⟨R, hRcard, hRsub⟩ := hstar
      refine ⟨R, hRcard, Finset.eq_of_subset_of_card_le ?_ ?_⟩
      · exact fun A hA => mem_filter.mpr ⟨hsub hA, hRsub A hA⟩
      · rw [card_star_family n k r R hRcard hrk, hcard]
    · push Not at hstar
      have hlt := ekr_nonstar_strict_lt k r hr hrk' n hn 𝓕 hsub hint hstar
      omega

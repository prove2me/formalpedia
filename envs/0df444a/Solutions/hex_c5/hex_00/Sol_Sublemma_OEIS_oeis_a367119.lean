-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a367119
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:58:07.493491+00:00
-- url     : https://prove2.me/submissions/5cd0c86e-57a8-41ba-b353-b93acb81064f

import Mathlib
import Definitions.hex_64.hex_e0.Def_Sublemma_Rem_oeis_a367119

set_option autoImplicit false

open Problem

open Finset Problem
namespace OMA.P_oeis_a367119

lemma point_card (n : ℕ) : Fintype.card (Point n) = 3*n+3 := by
  simp [Point]; omega

lemma side_card (n : ℕ) (i : Fin 3) : (side n i).card = n+2 := by
  simp [side]; omega

lemma side_inter_card (n : ℕ) (i j : Fin 3) (h : i ≠ j) :
    (side n i ∩ side n j).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  rcases p with p | p <;> rcases q with q | q <;> simp [side] at hp hq ⊢
  · revert h hp hq
    decide +revert
  all_goals grind

lemma card_split {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (k l : ℕ) :
    ((univ.powersetCard (k+l)).filter fun q => (q ∩ s).card = k).card =
      s.card.choose k * (Fintype.card α - s.card).choose l := by
  classical
  have h : ((univ.powersetCard (k+l)).filter fun q => (q ∩ s).card = k).card =
      (s.powersetCard k ×ˢ (univ \ s).powersetCard l).card := by
    apply card_bij (fun q _ => (q ∩ s, q \ s))
    · intro q hq
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hq
      simp only [mem_product, mem_powersetCard]
      refine ⟨⟨inter_subset_right, hq.2⟩, ⟨?_, ?_⟩⟩
      · intro x hx
        simp only [mem_sdiff, mem_univ, true_and]
        exact (mem_sdiff.mp hx).2
      · have := card_inter_add_card_sdiff q s
        omega
    · intro q _ r _ e
      simpa [sdiff_union_inter] using congrArg (fun p => p.2 ∪ p.1) e
    · rintro ⟨u,v⟩ huv
      obtain ⟨⟨hu, hku⟩, hv, hkv⟩ := (mem_product.mp huv).imp mem_powersetCard.mp mem_powersetCard.mp
      have hd := disjoint_of_subset_left hv disjoint_sdiff_self_left
      have hi : (u ∪ v) ∩ s = u := by
        rw [union_inter_distrib_right, inter_eq_left.mpr hu, disjoint_iff_inter_eq_empty.mp hd, union_empty]
      have hj : (u ∪ v) \ s = v := by
        rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hu, sdiff_eq_self_of_disjoint hd, empty_union]
      refine ⟨u ∪ v, ?_, Prod.ext hi hj⟩
      simp [hi, card_union_of_disjoint (disjoint_of_subset_left hu hd.symm), hku, hkv]
  rw [h, card_product, card_powersetCard, card_powersetCard,
    card_sdiff_of_subset (subset_univ _), card_univ]

lemma bad_card {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    ((univ.powersetCard 4).filter fun q => 2 < (q ∩ s).card).card =
      s.card.choose 4 + s.card.choose 3 * (Fintype.card α - s.card) := by
  classical
  have he : (univ.powersetCard 4).filter (fun q => 2 < (q ∩ s).card) =
      ((univ.powersetCard 4).filter fun q => (q ∩ s).card = 3) ∪
      ((univ.powersetCard 4).filter fun q => (q ∩ s).card = 4) := by
    ext q
    simp only [mem_filter, mem_union]
    have := card_le_card (inter_subset_left : q ∩ s ⊆ q)
    simp [mem_powersetCard]
    omega
  rw [he, card_union_of_disjoint]
  · simpa [add_comm] using congrArg₂ (· + ·) (card_split s 3 1) (card_split s 4 0)
  · exact disjoint_left.mpr fun q h3 h4 => by grind

lemma chords_count (n : ℕ) :
    (chords n).card + 3 * (n+2).choose 2 = (3*n+3).choose 2 := by
  classical
  have hd : ((univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
      (fun i => (side n i).powersetCard 2) := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro c hc hc'
    have hci := mem_powersetCard.mp hc
    have hcj := mem_powersetCard.mp hc'
    have hh := card_le_card (subset_inter hci.1 hcj.1)
    have := side_inter_card n i j hij
    omega
  have he : ((univ.powersetCard 2).filter fun c => ¬ ∀ i : Fin 3, ¬ c ⊆ side n i) =
      univ.biUnion (fun i => (side n i).powersetCard 2) := by
    ext c
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, not_forall,
      not_not, mem_biUnion, mem_univ, true_and]
    tauto
  have hh := card_filter_add_card_filter_not (s := (univ : Finset (Point n)).powersetCard 2)
    (fun c => ∀ i : Fin 3, ¬ c ⊆ side n i)
  rw [he, card_biUnion hd] at hh
  simpa [chords, card_powersetCard, side_card, point_card, add_comm] using hh

lemma crossings_count (n : ℕ) :
    (crossings n).card + 3 * ((n+2).choose 4 + (n+2).choose 3 * (2*n+1)) =
      (3*n+3).choose 4 := by
  classical
  let B := fun i : Fin 3 => (univ.powersetCard 4).filter
    fun q : Finset (Point n) => 2 < (q ∩ side n i).card
  have hd : ((univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint B := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro q hqi hqj
    simp only [B, mem_filter, mem_powersetCard, subset_univ, true_and] at hqi hqj
    have hu : (q ∩ side n i) ∪ (q ∩ side n j) ⊆ q :=
      union_subset inter_subset_left inter_subset_left
    have hI : (q ∩ side n i) ∩ (q ∩ side n j) ⊆ side n i ∩ side n j := by
      intro x hx
      simp only [mem_inter] at hx ⊢
      exact ⟨hx.1.2, hx.2.2⟩
    have huc := card_le_card hu
    have hic := card_le_card hI
    have hs := side_inter_card n i j hij
    have hcard := card_union_add_card_inter (q ∩ side n i) (q ∩ side n j)
    omega
  have he : ((univ.powersetCard 4).filter fun q =>
      ¬ ∀ i : Fin 3, (q ∩ side n i).card ≤ 2) = univ.biUnion B := by
    ext q
    simp only [B, mem_filter, mem_biUnion, mem_univ, true_and, not_forall, not_le]
    tauto
  have hB : ∀ i : Fin 3, (B i).card =
      (n+2).choose 4 + (n+2).choose 3 * (2*n+1) := by
    intro i
    dsimp [B]
    rw [bad_card, side_card, point_card]
    congr 2
    omega
  have hh := card_filter_add_card_filter_not (s := (univ : Finset (Point n)).powersetCard 4)
    (fun q => ∀ i : Fin 3, (q ∩ side n i).card ≤ 2)
  rw [he, card_biUnion hd] at hh
  simpa [crossings, card_powersetCard, hB, point_card, add_comm] using hh

lemma choose_three_rat (m : ℕ) :
    (m.choose 3 : ℚ) = (m:ℚ)*((m:ℚ)-1)*((m:ℚ)-2)/6 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.choose_succ_succ]
    simp only [Nat.cast_add, Nat.cast_succ]
    rw [ih, Nat.cast_choose_two]
    ring

lemma choose_four_rat (m : ℕ) :
    (m.choose 4 : ℚ) = (m:ℚ)*((m:ℚ)-1)*((m:ℚ)-2)*((m:ℚ)-3)/24 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.choose_succ_succ]
    simp only [Nat.cast_add, Nat.cast_succ]
    rw [ih, choose_three_rat]
    ring

end OMA.P_oeis_a367119

open OMA.P_oeis_a367119

theorem solution : ∀ n : ℕ,
    (a n : ℚ) = (3 / 2 : ℚ) * (3 * (n : ℚ)^4 + 4 * (n : ℚ)^3 +
      3 * (n : ℚ)^2 + 4 * (n : ℚ) + 2) := by
  intro n
  have hd := congrArg (Nat.cast : ℕ → ℚ) (chords_count n)
  have hx := congrArg (Nat.cast : ℕ → ℚ) (crossings_count n)
  simp [a, Nat.cast_choose_two, choose_three_rat, choose_four_rat] at hd hx ⊢
  linarith

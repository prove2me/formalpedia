-- Prove2me | solution 1 for GapCliqueLB.Clique.proposition_5_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:59:16.54185+00:00
-- url     : https://prove2.me/submissions/199e472b-cab6-4b3d-9d7c-b9a5d00e5b76

import Mathlib
import Definitions.hex_6c.hex_f0.Def_GapCliqueLB_Clique_Dispersers

/-!
# Proposition 5.5 and the attained minimum `b h`
-/

set_option autoImplicit false

namespace GCXP55

open GapCliqueLB.Clique

section P55

variable {h : ℕ}

theorem pc_card_le (B : Finset (Finset (Fin h))) (hB : B ∈ PairCover h)
    (A : Finset (Fin h)) (hA : A ∈ B) : A.card ≤ 3 := by
  rcases hB.1 A hA with h2 | h3 <;> omega

theorem pc_unique (B : Finset (Finset (Fin h))) (hB : B ∈ PairCover h) {i j : Fin h}
    (hij : i ≠ j) {A A' : Finset (Fin h)} (hA : A ∈ B) (hA' : A' ∈ B)
    (hiA : i ∈ A) (hjA : j ∈ A) (hiA' : i ∈ A') (hjA' : j ∈ A') : A = A' :=
  (hB.2 i j hij).unique ⟨hA, hiA, hjA⟩ ⟨hA', hiA', hjA'⟩

theorem choose_two_facts {x : ℕ} (hx : x ≤ 3) :
    x.choose 2 ≤ 3 ∧ (x = 3 ∨ x.choose 2 ≤ 1) := by
  interval_cases x <;> decide

theorem pc_three_lt (hh : 5 ≤ h) (B : Finset (Finset (Fin h))) (hB : B ∈ PairCover h) :
    3 < B.card := by
  classical
  have hsub : (Finset.univ : Finset (Fin h)).powersetCard 2 ⊆
      B.biUnion (fun A => A.powersetCard 2) := by
    intro P hP
    rw [Finset.mem_powersetCard] at hP
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hP.2
    obtain ⟨A, ⟨hA, hiA, hjA⟩, -⟩ := hB.2 i j hij
    rw [Finset.mem_biUnion]
    refine ⟨A, hA, ?_⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair hij⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := B) (t := fun A => A.powersetCard 2)
  have h3 : ∑ A ∈ B, (A.powersetCard 2).card ≤ ∑ _A ∈ B, 3 := by
    apply Finset.sum_le_sum
    intro A hA
    rw [Finset.card_powersetCard]
    exact (choose_two_facts (pc_card_le B hB A hA)).1
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h1
  rw [Finset.sum_const, smul_eq_mul] at h3
  have h4 : 10 ≤ h.choose 2 := by
    have := Nat.choose_le_choose 2 hh
    have e : (5 : ℕ).choose 2 = 10 := by decide
    omega
  omega

/-- The block with index `r`. -/
noncomputable def blk (B : Finset (Finset (Fin h))) (r : Fin B.card) : Finset (Fin h) :=
  ((blockIndex B).symm r).val

theorem blk_mem (B : Finset (Finset (Fin h))) (r : Fin B.card) : blk B r ∈ B :=
  ((blockIndex B).symm r).property

theorem blk_inj (B : Finset (Finset (Fin h))) (r r' : Fin B.card) (e : blk B r = blk B r') :
    r = r' :=
  (blockIndex B).symm.injective (Subtype.ext e)

theorem mem_T (B : Finset (Finset (Fin h))) (i : Fin h) (r : Fin B.card) :
    r ∈ indexedPartitionSets B i ↔ i ∉ blk B r := by
  unfold indexedPartitionSets partitionSets blk
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨A, hA, rfl⟩
    simpa using hA
  · intro hr
    exact ⟨(blockIndex B).symm r, hr, by simp⟩

theorem disp (B : Finset (Finset (Fin h))) (hB : B ∈ PairCover h) (I : Finset (Fin h))
    (hI : I.card = 4) (R : Finset (Fin B.card)) (hR : R.card = 3) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ R ⊆ indexedPartitionSets B i ∪ indexedPartitionSets B j := by
  classical
  have key : ∀ r r', (blk B r ∩ I).card = 3 → (blk B r' ∩ I).card = 3 → r = r' := by
    intro r r' h1 h2
    have hu : ((blk B r ∩ I) ∪ (blk B r' ∩ I)).card ≤ 4 := by
      rw [← hI]
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_union, Finset.mem_inter] at hx
      rcases hx with hx | hx <;> exact hx.2
    have := Finset.card_union_add_card_inter (blk B r ∩ I) (blk B r' ∩ I)
    have hc : 1 < ((blk B r ∩ I) ∩ (blk B r' ∩ I)).card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hc
    simp only [Finset.mem_inter] at hx hy
    apply blk_inj
    exact pc_unique B hB hxy (blk_mem B r) (blk_mem B r') hx.1.1 hy.1.1 hx.2.1 hy.2.1
  obtain ⟨r1, r2, r3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hR
  by_contra hcon
  have hsub : I.powersetCard 2 ⊆ ((blk B r1 ∩ I).powersetCard 2 ∪ (blk B r2 ∩ I).powersetCard 2) ∪
      (blk B r3 ∩ I).powersetCard 2 := by
    intro P hP
    rw [Finset.mem_powersetCard] at hP
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hP.2
    have hi : i ∈ I := hP.1 (by simp)
    have hj : j ∈ I := hP.1 (by simp)
    have hnr : ¬ ({r1, r2, r3} : Finset (Fin B.card)) ⊆
        indexedPartitionSets B i ∪ indexedPartitionSets B j := fun hs =>
      hcon ⟨i, hi, j, hj, hij, hs⟩
    rw [Finset.not_subset] at hnr
    obtain ⟨r, hr, hnot⟩ := hnr
    simp only [Finset.mem_union, mem_T, not_or, not_not] at hnot
    have hPr : ({i, j} : Finset (Fin h)) ∈ (blk B r ∩ I).powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair hij⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hnot.1, hi⟩
      · exact Finset.mem_inter.mpr ⟨hnot.2, hj⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> simp [hPr]
  have c1 := Finset.card_le_card hsub
  have c2 := Finset.card_union_le ((blk B r1 ∩ I).powersetCard 2 ∪ (blk B r2 ∩ I).powersetCard 2)
    ((blk B r3 ∩ I).powersetCard 2)
  have c3 := Finset.card_union_le ((blk B r1 ∩ I).powersetCard 2) ((blk B r2 ∩ I).powersetCard 2)
  simp only [Finset.card_powersetCard] at c1 c2 c3
  rw [hI] at c1
  have e6 : (4 : ℕ).choose 2 = 6 := by decide
  have b1 : (blk B r1 ∩ I).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (pc_card_le B hB _ (blk_mem B r1))
  have b2 : (blk B r2 ∩ I).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (pc_card_le B hB _ (blk_mem B r2))
  have b3 : (blk B r3 ∩ I).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (pc_card_le B hB _ (blk_mem B r3))
  have f1 := choose_two_facts b1
  have f2 := choose_two_facts b2
  have f3 := choose_two_facts b3
  have k12 : (blk B r1 ∩ I).card ≠ 3 ∨ (blk B r2 ∩ I).card ≠ 3 := by
    by_contra hc; push Not at hc; exact h12 (key _ _ hc.1 hc.2)
  have k13 : (blk B r1 ∩ I).card ≠ 3 ∨ (blk B r3 ∩ I).card ≠ 3 := by
    by_contra hc; push Not at hc; exact h13 (key _ _ hc.1 hc.2)
  have k23 : (blk B r2 ∩ I).card ≠ 3 ∨ (blk B r3 ∩ I).card ≠ 3 := by
    by_contra hc; push Not at hc; exact h23 (key _ _ hc.1 hc.2)
  omega

end P55

theorem prop55 (h : ℕ) (hh : 5 ≤ h)
    (B : Finset (Finset (Fin h))) (hB : B ∈ PairCover h) :
    PairwiseCoveringDisperser (indexedPartitionSets B) 3 3 ∧
      ∀ i j : Fin h, i ≠ j →
        (partitionSets B i ∪ partitionSets B j).card = B.card - 1 := by
  classical
  refine ⟨⟨?_, by norm_num, pc_three_lt hh B hB, by norm_num, by omega,
    fun I hI R hR => disp B hB I hI R hR⟩, ?_⟩
  · intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin h, j ≠ i := by
      by_cases hi : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [hi]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, fun e => hi e.symm⟩
    obtain ⟨A, ⟨hA, hiA, -⟩, -⟩ := hB.2 i j (Ne.symm hj)
    rw [Finset.ssubset_univ_iff]
    intro e
    have hr : blockIndex B ⟨A, hA⟩ ∈ indexedPartitionSets B i := by
      rw [e]; exact Finset.mem_univ _
    rw [mem_T] at hr
    apply hr
    simpa [blk] using hiA
  · intro i j hij
    have hU : partitionSets B i ∪ partitionSets B j =
        Finset.univ.filter (fun A : B => ¬ (i ∈ A.val ∧ j ∈ A.val)) := by
      ext A
      simp only [partitionSets, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hC : (Finset.univ.filter (fun A : B => (i ∈ A.val ∧ j ∈ A.val))).card = 1 := by
      obtain ⟨A, ⟨hA, hiA, hjA⟩, huniq⟩ := hB.2 i j hij
      rw [Finset.card_eq_one]
      refine ⟨⟨A, hA⟩, ?_⟩
      ext A'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hA'
        exact Subtype.ext (huniq A'.val ⟨A'.property, hA'.1, hA'.2⟩)
      · rintro rfl
        exact ⟨hiA, hjA⟩
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset B))
      (fun A : B => (i ∈ A.val ∧ j ∈ A.val))
    rw [Finset.card_univ, Fintype.card_coe] at this
    rw [hU]
    omega

end GCXP55

open GapCliqueLB.Clique in
/-- Proposition 5.5, PDF p. 20. -/
theorem solution (h : ℕ) (hh : 5 ≤ h)
    (B : Finset (Finset (Fin h))) (hB : B ∈ PairCover h) :
    PairwiseCoveringDisperser (indexedPartitionSets B) 3 3 ∧
      ∀ i j : Fin h, i ≠ j →
        (partitionSets B i ∪ partitionSets B j).card = B.card - 1 :=
  GCXP55.prop55 h hh B hB

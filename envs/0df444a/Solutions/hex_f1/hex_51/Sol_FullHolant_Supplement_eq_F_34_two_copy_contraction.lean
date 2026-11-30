-- Prove2me | solution 1 for FullHolant.Supplement.eq_F_34_two_copy_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:05:31.520062+00:00
-- url     : https://prove2.me/submissions/4effb7f8-8fd1-4861-b8c2-30f2e23ce5c3

import Mathlib

set_option autoImplicit false

open Finset

theorem solution (a b : ℂ) (q : Finset (Fin 6) → ℂ) (M : Finset (Fin 6) → ℂ)
    (hM : ∀ Z, M Z = (if Z = ∅ then a else 0) + (if Z = univ then b else 0) +
      (if Z.card = 3 then q Z else 0))
    (A B Ax By : Finset (Fin 6)) (π : Fin 6 ≃ Fin 6)
    (hA : A.card = 2) (hB : B.card = 2) (hAx : Ax ⊆ A) (hBy : By ⊆ B)
    (hwt : Ax.card + By.card = 2) (hπ : ∀ r, r ∉ A → π r ∉ B) :
    (∑ Z₁ : Finset (Fin 6), ∑ Z₂ : Finset (Fin 6),
        if Z₁ ∩ A = Ax ∧ Z₂ ∩ B = By ∧ (∀ r, r ∉ A → (π r ∈ Z₂ ↔ r ∉ Z₁))
        then M Z₁ * M Z₂ else 0) =
      a * b * ((if Ax = ∅ ∧ By = B then 1 else 0) + (if Ax = A ∧ By = ∅ then 1 else 0)) +
      ∑ T ∈ (univ \ A).powersetCard (3 - Ax.card),
        q (Ax ∪ T) * q (By ∪ ((univ \ B) \ T.map π.toEmbedding)) := by
  classical
  -- π maps the complement of A onto the complement of B
  have hsurj : ∀ j, j ∉ B → π.symm j ∉ A := by
    intro j hj hjA
    have hsub : (univ \ A).map π.toEmbedding ⊆ univ \ B := by
      intro x hx
      simp only [mem_map, mem_sdiff, mem_univ, true_and, Equiv.coe_toEmbedding] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      simpa using hπ r hr
    have hc : (univ \ B).card ≤ ((univ \ A).map π.toEmbedding).card := by
      rw [card_map, card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
        hA, hB]
    have heq := eq_of_subset_of_card_le hsub hc
    have hjm : j ∈ (univ \ A).map π.toEmbedding := by
      rw [heq]; simpa using hj
    simp only [mem_map, mem_sdiff, mem_univ, true_and, Equiv.coe_toEmbedding] at hjm
    obtain ⟨r, hr, hrj⟩ := hjm
    apply hr
    have : π.symm j = r := by rw [← hrj]; simp
    rw [← this]; exact hjA
  -- the second copy is determined by the first
  set Z2s : Finset (Fin 6) → Finset (Fin 6) := fun Z₁ =>
    By ∪ (univ \ B).filter (fun j => π.symm j ∉ Z₁) with hZ2s
  have hcond : ∀ Z₁ Z₂ : Finset (Fin 6),
      (Z₂ ∩ B = By ∧ ∀ r, r ∉ A → (π r ∈ Z₂ ↔ r ∉ Z₁)) ↔ Z₂ = Z2s Z₁ := by
    intro Z₁ Z₂
    constructor
    · rintro ⟨h1, h2⟩
      ext j
      by_cases hj : j ∈ B
      · have hjBy : j ∈ By ↔ j ∈ Z₂ := by rw [← h1]; simp [hj]
        simp [hZ2s, hj, hjBy]
      · have h3 := h2 (π.symm j) (hsurj j hj)
        simp only [Equiv.apply_symm_apply] at h3
        have hjBy : j ∉ By := fun h => hj (hBy h)
        simp [hZ2s, hj, hjBy, h3]
    · rintro rfl
      constructor
      · ext j
        constructor
        · intro h
          simp only [mem_inter] at h
          obtain ⟨h1, h2⟩ := h
          simp only [hZ2s, mem_union, mem_filter, mem_sdiff, mem_univ, true_and] at h1
          rcases h1 with h1 | ⟨h1, _⟩
          · exact h1
          · exact absurd h2 h1
        · intro h
          exact mem_inter.mpr ⟨mem_union_left _ h, hBy h⟩
      · intro r hr
        have hrB := hπ r hr
        have hrBy : π r ∉ By := fun h => hrB (hBy h)
        simp [hZ2s, hrB, hrBy]
  -- collapse the inner sum
  have hstep1 : (∑ Z₁ : Finset (Fin 6), ∑ Z₂ : Finset (Fin 6),
        if Z₁ ∩ A = Ax ∧ Z₂ ∩ B = By ∧ (∀ r, r ∉ A → (π r ∈ Z₂ ↔ r ∉ Z₁))
        then M Z₁ * M Z₂ else 0) =
      ∑ Z₁ ∈ univ.filter (fun Z₁ : Finset (Fin 6) => Z₁ ∩ A = Ax), M Z₁ * M (Z2s Z₁) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro Z₁ _
    by_cases h : Z₁ ∩ A = Ax
    · simp only [h, true_and, if_true]
      have : ∀ Z₂ : Finset (Fin 6),
          (if Z₂ ∩ B = By ∧ (∀ r, r ∉ A → (π r ∈ Z₂ ↔ r ∉ Z₁)) then M Z₁ * M Z₂ else 0) =
          (if Z₂ = Z2s Z₁ then M Z₁ * M Z₂ else 0) := by
        intro Z₂
        exact if_congr (hcond Z₁ Z₂) rfl rfl
      rw [sum_congr rfl (fun Z₂ _ => this Z₂), sum_ite_eq']
      simp
    · simp [h]
  rw [hstep1]
  set s := univ.filter (fun Z₁ : Finset (Fin 6) => Z₁ ∩ A = Ax) with hs
  -- split the first factor
  have hsplit : ∀ Z₁ : Finset (Fin 6), M Z₁ * M (Z2s Z₁) =
      (if Z₁ = ∅ then a * M (Z2s ∅) else 0) + (if Z₁ = univ then b * M (Z2s univ) else 0) +
      (if Z₁.card = 3 then q Z₁ * M (Z2s Z₁) else 0) := by
    intro Z₁
    rw [hM Z₁]
    by_cases h1 : Z₁ = ∅
    · subst h1
      have h2 : (∅ : Finset (Fin 6)) ≠ univ := by
        intro h; have := congrArg Finset.card h; simp at this
      simp [h2]
    · by_cases h2 : Z₁ = univ
      · subst h2
        simp [h1]
      · simp only [h1, h2, if_false, zero_add]
        split_ifs <;> ring
  rw [sum_congr rfl (fun Z₁ _ => hsplit Z₁), sum_add_distrib, sum_add_distrib,
    sum_ite_eq', sum_ite_eq']
  have hmem0 : (∅ : Finset (Fin 6)) ∈ s ↔ Ax = ∅ := by
    rw [hs, mem_filter]; simp [eq_comm]
  have hmem1 : (univ : Finset (Fin 6)) ∈ s ↔ Ax = A := by
    rw [hs, mem_filter]; simp [eq_comm]
  -- the two endpoint evaluations
  have hByc : By.card ≤ 2 := hB ▸ card_le_card hBy
  have hM0 : M (Z2s ∅) = if By = B then b else 0 := by
    have hZ : Z2s ∅ = By ∪ (univ \ B) := by
      rw [hZ2s]; congr 1; ext j; simp
    have hdisj : Disjoint By (univ \ B) := by
      rw [disjoint_left]; intro x hx; simp [hBy hx]
    have hcard : (Z2s ∅).card = By.card + 4 := by
      rw [hZ, card_union_of_disjoint hdisj, card_sdiff_of_subset (subset_univ _), hB]; simp
    have hne : Z2s ∅ ≠ ∅ := by
      intro h; rw [h] at hcard; simp at hcard
    have huniv : Z2s ∅ = univ ↔ By = B := by
      constructor
      · intro h
        apply Subset.antisymm hBy
        intro j hj
        have : j ∈ Z2s ∅ := by rw [h]; exact mem_univ _
        rw [hZ] at this
        simp only [mem_union, mem_sdiff, mem_univ, true_and] at this
        rcases this with h' | h'
        · exact h'
        · exact absurd hj h'
      · intro h
        rw [hZ, h]; ext j; simp
    rw [hM, if_neg hne, hcard]
    by_cases hb : By = B
    · rw [if_pos (huniv.mpr hb), if_pos hb]; simp
    · rw [if_neg (fun h => hb (huniv.mp h)), if_neg hb]; simp
  have hM1 : M (Z2s univ) = if By = ∅ then a else 0 := by
    have hZ : Z2s univ = By := by
      rw [hZ2s]; ext j; simp
    have hnu : By ≠ univ := by
      intro h; have := congrArg Finset.card h; simp at this; omega
    have hc3 : By.card ≠ 3 := by omega
    rw [hZ, hM, if_neg hnu, if_neg hc3]
    by_cases hb : By = ∅ <;> simp [hb]
  -- the central assignments
  have hfilt : ∀ Z₁ : Finset (Fin 6), (univ \ B).filter (fun j => π.symm j ∉ Z₁) =
      ((univ \ A) \ Z₁).map π.toEmbedding := by
    intro Z₁
    ext j
    simp only [mem_filter, mem_sdiff, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨hj, hjZ⟩
      exact ⟨π.symm j, ⟨hsurj j hj, hjZ⟩, by simp⟩
    · rintro ⟨r, ⟨hr, hrZ⟩, rfl⟩
      exact ⟨hπ r hr, by simpa using hrZ⟩
  have hZ2T : ∀ Z₁ : Finset (Fin 6), Z₁ ∩ A = Ax →
      Z2s Z₁ = By ∪ ((univ \ B) \ (Z₁ \ A).map π.toEmbedding) := by
    intro Z₁ hZ₁
    simp only [hZ2s]
    congr 1
    ext j
    simp only [mem_filter, mem_sdiff, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨hj, hjZ⟩
      refine ⟨hj, ?_⟩
      rintro ⟨r, ⟨hrZ, _⟩, rfl⟩
      exact hjZ (by simpa using hrZ)
    · rintro ⟨hj, hjn⟩
      refine ⟨hj, fun hjZ => hjn ⟨π.symm j, ⟨hjZ, hsurj j hj⟩, by simp⟩⟩
  have hcardZ : ∀ Z₁ : Finset (Fin 6), Z₁ ∩ A = Ax → Z₁.card = 3 → (Z2s Z₁).card = 3 := by
    intro Z₁ hZ₁ hc
    have hdisj : Disjoint By ((univ \ B).filter (fun j => π.symm j ∉ Z₁)) := by
      rw [disjoint_left]; intro x hx; simp [hBy hx]
    have h1 : (Z2s Z₁).card = By.card + ((univ \ A) \ Z₁).card := by
      rw [hZ2s]; simp only
      rw [card_union_of_disjoint hdisj, hfilt, card_map]
    have h2 := card_inter_add_card_sdiff Z₁ A
    have h3 := card_sdiff_add_card_inter (univ \ A) Z₁
    have h4 : (univ \ A) ∩ Z₁ = Z₁ \ A := by
      ext x; simp; tauto
    rw [h4, card_sdiff_of_subset (subset_univ _), hA] at h3
    rw [hZ₁] at h2
    simp only [card_univ, Fintype.card_fin] at h3
    omega
  have hAxc : Ax.card ≤ 2 := hA ▸ card_le_card hAx
  have hcentral : (∑ Z₁ ∈ s, if Z₁.card = 3 then q Z₁ * M (Z2s Z₁) else 0) =
      ∑ T ∈ (univ \ A).powersetCard (3 - Ax.card),
        q (Ax ∪ T) * q (By ∪ ((univ \ B) \ T.map π.toEmbedding)) := by
    rw [← sum_filter]
    apply Finset.sum_nbij' (fun Z₁ => Z₁ \ A) (fun T => Ax ∪ T)
    · intro Z₁ hZ₁
      simp only [hs, mem_filter, mem_univ, true_and, coe_filter, Set.mem_setOf_eq] at hZ₁
      obtain ⟨hZA, hc⟩ := hZ₁
      simp only [Set.mem_setOf_eq, mem_powersetCard]
      refine ⟨fun x hx => by simp at hx ⊢; exact hx.2, ?_⟩
      have h2 := card_inter_add_card_sdiff Z₁ A
      rw [hZA] at h2
      omega
    · intro T hT
      simp only [Set.mem_setOf_eq, mem_powersetCard] at hT
      obtain ⟨hTA, hTc⟩ := hT
      have hTA' : ∀ x ∈ T, x ∉ A := fun x hx => by simpa using hTA hx
      simp only [hs, mem_filter, mem_univ, true_and, coe_filter, Set.mem_setOf_eq]
      have hdisj : Disjoint Ax T := by
        rw [disjoint_left]; intro x hx hxT; exact hTA' x hxT (hAx hx)
      refine ⟨?_, ?_⟩
      · ext x; simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hx | hx, hxA⟩
          · exact hx
          · exact absurd hxA (hTA' x hx)
        · intro hx; exact ⟨Or.inl hx, hAx hx⟩
      · rw [card_union_of_disjoint hdisj, hTc]; omega
    · intro Z₁ hZ₁
      simp only [hs, mem_filter, mem_univ, true_and, coe_filter, Set.mem_setOf_eq] at hZ₁
      obtain ⟨hZA, _⟩ := hZ₁
      ext x
      simp only [mem_union, mem_sdiff]
      constructor
      · rintro (hx | ⟨hx, _⟩)
        · rw [← hZA] at hx; exact (mem_inter.mp hx).1
        · exact hx
      · intro hx
        by_cases hxA : x ∈ A
        · left; rw [← hZA]; exact mem_inter.mpr ⟨hx, hxA⟩
        · right; exact ⟨hx, hxA⟩
    · intro T hT
      simp only [Set.mem_setOf_eq, mem_powersetCard] at hT
      have hTA' : ∀ x ∈ T, x ∉ A := fun x hx => by simpa using hT.1 hx
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hx | hx, hxA⟩
        · exact absurd (hAx hx) hxA
        · exact hx
      · intro hx; exact ⟨Or.inr hx, hTA' x hx⟩
    · intro Z₁ hZ₁
      simp only [hs, mem_filter, mem_univ, true_and] at hZ₁
      obtain ⟨hZA, hc⟩ := hZ₁
      have hinv : Ax ∪ (Z₁ \ A) = Z₁ := by
        ext x
        simp only [mem_union, mem_sdiff]
        constructor
        · rintro (hx | ⟨hx, _⟩)
          · rw [← hZA] at hx; exact (mem_inter.mp hx).1
          · exact hx
        · intro hx
          by_cases hxA : x ∈ A
          · left; rw [← hZA]; exact mem_inter.mpr ⟨hx, hxA⟩
          · right; exact ⟨hx, hxA⟩
      have hc2 := hcardZ Z₁ hZA hc
      have hne : Z2s Z₁ ≠ ∅ := by intro h; rw [h] at hc2; simp at hc2
      have hnu : Z2s Z₁ ≠ univ := by intro h; rw [h] at hc2; simp at hc2
      rw [hinv, hM (Z2s Z₁), if_neg hne, if_neg hnu, if_pos hc2, ← hZ2T Z₁ hZA]
      ring
  rw [hcentral, hM0, hM1]
  have hAne : (∅ : Finset (Fin 6)) ≠ A := by intro h; rw [← h] at hA; simp at hA
  have hBne : B ≠ ∅ := by intro h; rw [h] at hB; simp at hB
  clear hcentral hcardZ hZ2T hfilt hsplit hstep1 hcond hM0 hM1
  have hc1 : ¬ (Ax = ∅ ∧ Ax = A) := by rintro ⟨h1, h2⟩; exact hAne (h1.symm.trans h2)
  have hc2 : ¬ (By = B ∧ By = ∅) := by rintro ⟨h1, h2⟩; exact hBne (h1.symm.trans h2)
  simp only [hmem0, hmem1]
  by_cases h0 : Ax = ∅
  · have h1 : ¬ Ax = A := fun h => hc1 ⟨h0, h⟩
    rw [if_pos h0, if_neg h1]
    by_cases hb : By = B
    · rw [if_pos hb, if_pos ⟨h0, hb⟩, if_neg (show ¬ (Ax = A ∧ By = ∅) from fun h => h1 h.1)]; ring
    · rw [if_neg hb, if_neg (show ¬ (Ax = ∅ ∧ By = B) from fun h => hb h.2), if_neg (show ¬ (Ax = A ∧ By = ∅) from fun h => h1 h.1)]; ring
  · rw [if_neg h0, if_neg (show ¬ (Ax = ∅ ∧ By = B) from fun h => h0 h.1)]
    by_cases h1 : Ax = A
    · rw [if_pos h1]
      by_cases hb1 : By = ∅
      · rw [if_pos hb1, if_pos ⟨h1, hb1⟩]; ring
      · rw [if_neg hb1, if_neg (show ¬ (Ax = A ∧ By = ∅) from fun h => hb1 h.2)]; ring
    · rw [if_neg h1, if_neg (show ¬ (Ax = A ∧ By = ∅) from fun h => h1 h.1)]; ring

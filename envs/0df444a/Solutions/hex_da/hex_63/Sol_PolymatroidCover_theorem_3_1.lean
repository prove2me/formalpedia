-- Prove2me | solution 1 for PolymatroidCover.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:21:06.517798+00:00
-- url     : https://prove2.me/submissions/702f248d-334a-4a3e-8bdf-97a47df757ef

import Mathlib
import Definitions.hex_13.hex_d6.Def_PolymatroidCover_IsPolymatroid
import Definitions.hex_14.hex_43.Def_PolymatroidCover_IsDPolymatroid
import Definitions.hex_3b.hex_22.Def_PolymatroidCover_chiCirc
import Definitions.hex_31.hex_71.Def_PolymatroidCover_IsValidColoring
import Definitions.hex_fa.hex_fa.Def_PolymatroidCover_Iter
import Definitions.hex_8d.hex_34.Def_PolymatroidCover_IsValidSeq
import Definitions.hex_38.hex_45.Def_PolymatroidCover_collapseColoring

open PolymatroidCover

-- corollary-3-6 (accepted proof)
theorem pc36_mem_foldr {n : ℕ} (l : List (Finset (Fin n))) (a : Fin n) :
    a ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, a ∈ s := by
  induction l with
  | nil => simp
  | cons s l ih => simp [ih]

theorem pc36_insert_le {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (e : Fin n) (Y : Finset (Fin n)) : f (insert e Y) ≤ f Y + f {e} := by
  have := hf.2.2 Y {e}
  rw [Finset.union_comm, ← Finset.insert_eq] at this
  omega

theorem pc36_subadd {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (W Z : Finset (Fin n)) : f (W ∪ Z) ≤ f W + ∑ e ∈ Z, f {e} := by
  induction Z using Finset.induction_on with
  | empty => simp
  | insert e Z he ih =>
    rw [Finset.sum_insert he, Finset.union_insert]
    have := pc36_insert_le f hf e (W ∪ Z)
    omega

theorem pc36_marg_anti {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (a : Fin n) (Y V : Finset (Fin n)) (hYV : Y ⊆ V) :
    marg f {a} V ≤ marg f {a} Y := by
  unfold marg
  have h1 := hf.2.2 ({a} ∪ Y) V
  have h2 : f Y ≤ f (({a} ∪ Y) ∩ V) :=
    hf.2.1 _ _ (fun x hx => Finset.mem_inter.2 ⟨Finset.mem_union_right _ hx, hYV hx⟩)
  have h3 : ({a} ∪ Y) ∪ V = {a} ∪ V := by
    rw [Finset.union_assoc, Finset.union_eq_right.2 hYV]
  rw [h3] at h1
  omega

theorem pc36_marg_le {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (a : Fin n) (Y : Finset (Fin n)) : marg f {a} Y ≤ f {a} := by
  unfold marg
  have := pc36_insert_le f hf a Y
  rw [← Finset.insert_eq]
  omega

theorem pc36_mem_blockSet {n k : ℕ} (T : List (Layer n k)) (j : Fin k) (x : Layer n k)
    (hx : x ∈ T) (hc : x.color = j) (a : Fin n) (ha : a ∈ x.block) : a ∈ blockSet T j := by
  unfold blockSet
  rw [pc36_mem_foldr]
  exact ⟨x.block, List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simp [hc]⟩, rfl⟩, ha⟩

theorem pc36_lemma_3_5 {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (hpair : IsAddingPair f h T a j) (hR : IsBlockingSet f col T a j ∅) :
    marg f {a} (addSet T j ∪ col j) = (f {a} : ℤ) := by
  set W := addSet T j ∪ blockSet T j with hW
  set D := col j \ blockSet T j with hD
  have hloopa := hloop a
  have haW : a ∉ W := by
    intro ha
    have := hpair.2
    unfold marg at this
    rw [← hW, Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 ha)] at this
    omega
  have haS : a ∉ col j := by
    intro ha
    rcases hpair.1 with hb | rfl
    · unfold blockUnion at hb
      rw [pc36_mem_foldr] at hb
      obtain ⟨s, hs, has⟩ := hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      have hsub := (hT t ht).2.1.1 has
      rw [Finset.mem_sdiff] at hsub
      by_cases hc : (T[t]'ht).color = j
      · exact haW (Finset.mem_union_right _
          (pc36_mem_blockSet T j _ (List.getElem_mem ht) hc a has))
      · exact Finset.disjoint_left.1 (hcol.1 _ _ hc) hsub.1 ha
    · apply hh
      rw [← hcol.2.1]
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, ha⟩
  set V := D ∪ W with hV
  have haV : a ∉ V := by
    rw [hV, Finset.mem_union, not_or]
    exact ⟨fun h' => haS (Finset.mem_sdiff.1 h').1, haW⟩
  have hWV : W ⊆ V := Finset.subset_union_right
  -- minimizer inequality at X = D
  have hmin := hR.2.1 D (subset_refl _)
  simp only [deficCond, defic, Finset.empty_union] at hmin
  have e1 : D ∪ insert a W = insert a V := by
    rw [hV, Finset.union_insert]
  rw [e1, sub_self] at hmin
  rw [Finset.sum_insert haV, Finset.sum_insert haW] at hmin
  have hpa := hpair.2
  unfold marg at hpa
  rw [← hW, ← Finset.insert_eq] at hpa
  have hsub := pc36_subadd f hf W (V \ W)
  rw [Finset.union_sdiff_of_subset hWV] at hsub
  have hsum := Finset.sum_sdiff hWV (f := fun e => (f {e} : ℤ))
  have hsub' : (f V : ℤ) ≤ f W + ∑ e ∈ V \ W, (f {e} : ℤ) := by exact_mod_cast hsub
  have hmV : marg f {a} V = f {a} := by
    have := pc36_marg_le f hf a V
    unfold marg at this ⊢
    rw [← Finset.insert_eq] at this ⊢
    linarith
  have hYV : addSet T j ∪ col j ⊆ V := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
    · by_cases hb : x ∈ blockSet T j
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hb)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hb⟩)
  have := pc36_marg_anti f hf a _ _ hYV
  have := pc36_marg_le f hf a (addSet T j ∪ col j)
  linarith

theorem pc36_indep_subset {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (I J : Finset (Fin n)) (hI : IsIndep f I) (hJI : J ⊆ I) : IsIndep f J := by
  unfold IsIndep at hI ⊢
  have h1 := pc36_subadd f hf J (I \ J)
  rw [Finset.union_sdiff_of_subset hJI] at h1
  have h2 := pc36_subadd f hf ∅ J
  rw [Finset.empty_union, hf.1] at h2
  have h3 := Finset.sum_sdiff hJI (f := fun e => f {e})
  omega

theorem pc36_valid {n k : ℕ} (f : Finset (Fin n) → ℕ) (S : Finset (Fin n))
    (col col' : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col) (a : Fin n) (j : Fin k)
    (hmem : ∀ r x, x ∈ col' r ↔ (x = a ∧ r = j) ∨ (x ≠ a ∧ x ∈ col r))
    (hind : ∀ r, IsIndep f (col' r)) : IsValidColoring f (insert a S) col' := by
  refine ⟨fun r s hrs => Finset.disjoint_left.2 fun x hx hx' => ?_, ?_, hind⟩
  · rw [hmem] at hx hx'
    rcases hx with ⟨rfl, rfl⟩ | ⟨hxa, hx⟩
    · rcases hx' with ⟨-, rfl⟩ | ⟨hxa, -⟩
      · exact hrs rfl
      · exact hxa rfl
    · rcases hx' with ⟨h', -⟩ | ⟨-, hx'⟩
      · exact hxa h'
      · exact Finset.disjoint_left.1 (hcol.1 r s hrs) hx hx'
  · ext x
    rw [← hcol.2.1, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and, hmem]
    constructor
    · rintro ⟨r, ⟨rfl, -⟩ | ⟨-, hx⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨r, hx⟩
    · rintro (rfl | ⟨r, hx⟩)
      · exact ⟨j, Or.inl ⟨rfl, rfl⟩⟩
      · by_cases hxa : x = a
        · exact ⟨j, Or.inl ⟨hxa, rfl⟩⟩
        · exact ⟨r, Or.inr ⟨hxa, hx⟩⟩

theorem pc312_cor36 {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (hpair : IsAddingPair f h T a j) (hR : IsBlockingSet f col T a j ∅) :
    (a = h → IsValidColoring f (insert h S) (addColoring col h j)) ∧
      (a ≠ h → ∀ (i' : ℕ) (hi' : i' < T.length), a ∈ (T[i']'hi').block →
        IsValidColoring f S (collapseColoring col a j (T[i']'hi').color)) := by
  have h35 := pc36_lemma_3_5 f hf hloop S col hcol h hh T hT a j hpair hR
  have hmC : marg f {a} (col j) = f {a} := by
    have := pc36_marg_anti f hf a (col j) (addSet T j ∪ col j) Finset.subset_union_right
    have := pc36_marg_le f hf a (col j)
    linarith
  have hloopa := hloop a
  have haC : a ∉ col j := by
    intro ha
    unfold marg at hmC
    rw [Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 ha)] at hmC
    omega
  have hinsC : IsIndep f (insert a (col j)) := by
    have hj := hcol.2.2 j
    unfold IsIndep at hj ⊢
    unfold marg at hmC
    rw [← Finset.insert_eq] at hmC
    rw [Finset.sum_insert haC]
    omega
  have hinS : ∀ r, a ∈ col r → a ∈ S := fun r har => by
    rw [← hcol.2.1]; exact Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _, har⟩
  refine ⟨fun hah => ?_, fun hah i' hi' ha => ?_⟩
  · subst hah
    refine pc36_valid f S col _ hcol a j (fun r x => ?_) (fun r => ?_)
    · unfold addColoring
      split_ifs with hr
      · subst hr
        rw [Finset.mem_insert]
        constructor
        · rintro (rfl | hx)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨fun hxa => haC (hxa ▸ hx), hx⟩
        · rintro (⟨rfl, -⟩ | ⟨-, hx⟩)
          · exact Or.inl rfl
          · exact Or.inr hx
      · constructor
        · intro hx
          exact Or.inr ⟨fun hxa => hh (hinS r (hxa ▸ hx)), hx⟩
        · rintro (⟨-, hrj⟩ | ⟨-, hx⟩)
          · exact absurd hrj hr
          · exact hx
    · unfold addColoring
      split_ifs with hr
      · exact hinsC
      · exact hcol.2.2 r
  · set j' := (T[i']'hi').color with hj'
    have haj' : a ∈ col j' := (Finset.mem_sdiff.1 ((hT i' hi').2.1.1 ha)).1
    have hjj' : j ≠ j' := fun e => haC (e ▸ haj')
    have haS : a ∈ S := hinS j' haj'
    have hnot : ∀ r, r ≠ j' → a ∉ col r := fun r hr har =>
      Finset.disjoint_left.1 (hcol.1 r j' hr) har haj'
    have := pc36_valid f S col (collapseColoring col a j j') hcol a j (fun r x => ?_) (fun r => ?_)
    · rwa [Finset.insert_eq_of_mem haS] at this
    · unfold collapseColoring
      split_ifs with hr hr'
      · subst hr
        rw [Finset.mem_insert]
        constructor
        · rintro (rfl | hx)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨fun hxa => haC (hxa ▸ hx), hx⟩
        · rintro (⟨rfl, -⟩ | ⟨-, hx⟩)
          · exact Or.inl rfl
          · exact Or.inr hx
      · subst hr'
        rw [Finset.mem_erase]
        constructor
        · rintro ⟨hxa, hx⟩
          exact Or.inr ⟨hxa, hx⟩
        · rintro (⟨-, hrj⟩ | h')
          · exact absurd hrj hr
          · exact h'
      · constructor
        · intro hx
          exact Or.inr ⟨fun hxa => hnot r hr' (hxa ▸ hx), hx⟩
        · rintro (⟨-, hrj⟩ | ⟨-, hx⟩)
          · exact absurd hrj hr
          · exact hx
    · unfold collapseColoring
      split_ifs with hr hr'
      · exact hinsC
      · exact pc36_indep_subset f hf _ _ (hcol.2.2 j') (Finset.erase_subset _ _)
      · exact hcol.2.2 r

-- lemma-3-7 (accepted proof)
theorem pc39_mem_foldr {n : ℕ} (l : List (Finset (Fin n))) (a : Fin n) :
    a ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, a ∈ s := by
  induction l with
  | nil => simp
  | cons s l ih => simp [ih]

theorem pc39_insert_le {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (e : Fin n) (Y : Finset (Fin n)) : f (insert e Y) ≤ f Y + f {e} := by
  have := hf.2.2 Y {e}
  rw [Finset.union_comm, ← Finset.insert_eq] at this
  omega

theorem pc39_subadd {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (W Z : Finset (Fin n)) : f (W ∪ Z) ≤ f W + ∑ e ∈ Z, f {e} := by
  induction Z using Finset.induction_on with
  | empty => simp
  | insert e Z he ih =>
    rw [Finset.sum_insert he, Finset.union_insert]
    have := pc39_insert_le f hf e (W ∪ Z)
    omega

theorem pc39_marg_anti {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (a : Fin n) (Y V : Finset (Fin n)) (hYV : Y ⊆ V) :
    marg f {a} V ≤ marg f {a} Y := by
  unfold marg
  have h1 := hf.2.2 ({a} ∪ Y) V
  have h2 : f Y ≤ f (({a} ∪ Y) ∩ V) :=
    hf.2.1 _ _ (fun x hx => Finset.mem_inter.2 ⟨Finset.mem_union_right _ hx, hYV hx⟩)
  have h3 : ({a} ∪ Y) ∪ V = {a} ∪ V := by
    rw [Finset.union_assoc, Finset.union_eq_right.2 hYV]
  rw [h3] at h1
  omega

theorem pc39_marg_le {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (a : Fin n) (Y : Finset (Fin n)) : marg f {a} Y ≤ f {a} := by
  unfold marg
  have := pc39_insert_le f hf a Y
  rw [← Finset.insert_eq]
  omega

theorem pc39_mem_blockSet {n k : ℕ} (T : List (Layer n k)) (j : Fin k) (x : Layer n k)
    (hx : x ∈ T) (hc : x.color = j) (a : Fin n) (ha : a ∈ x.block) : a ∈ blockSet T j := by
  unfold blockSet
  rw [pc39_mem_foldr]
  exact ⟨x.block, List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simp [hc]⟩, rfl⟩, ha⟩

theorem pc39_lemma_3_5 {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (hpair : IsAddingPair f h T a j) (hR : IsBlockingSet f col T a j ∅) :
    marg f {a} (addSet T j ∪ col j) = (f {a} : ℤ) := by
  set W := addSet T j ∪ blockSet T j with hW
  set D := col j \ blockSet T j with hD
  have hloopa := hloop a
  have haW : a ∉ W := by
    intro ha
    have := hpair.2
    unfold marg at this
    rw [← hW, Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 ha)] at this
    omega
  have haS : a ∉ col j := by
    intro ha
    rcases hpair.1 with hb | rfl
    · unfold blockUnion at hb
      rw [pc39_mem_foldr] at hb
      obtain ⟨s, hs, has⟩ := hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      have hsub := (hT t ht).2.1.1 has
      rw [Finset.mem_sdiff] at hsub
      by_cases hc : (T[t]'ht).color = j
      · exact haW (Finset.mem_union_right _
          (pc39_mem_blockSet T j _ (List.getElem_mem ht) hc a has))
      · exact Finset.disjoint_left.1 (hcol.1 _ _ hc) hsub.1 ha
    · apply hh
      rw [← hcol.2.1]
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, ha⟩
  set V := D ∪ W with hV
  have haV : a ∉ V := by
    rw [hV, Finset.mem_union, not_or]
    exact ⟨fun h' => haS (Finset.mem_sdiff.1 h').1, haW⟩
  have hWV : W ⊆ V := Finset.subset_union_right
  -- minimizer inequality at X = D
  have hmin := hR.2.1 D (subset_refl _)
  simp only [deficCond, defic, Finset.empty_union] at hmin
  have e1 : D ∪ insert a W = insert a V := by
    rw [hV, Finset.union_insert]
  rw [e1, sub_self] at hmin
  rw [Finset.sum_insert haV, Finset.sum_insert haW] at hmin
  have hpa := hpair.2
  unfold marg at hpa
  rw [← hW, ← Finset.insert_eq] at hpa
  have hsub := pc39_subadd f hf W (V \ W)
  rw [Finset.union_sdiff_of_subset hWV] at hsub
  have hsum := Finset.sum_sdiff hWV (f := fun e => (f {e} : ℤ))
  have hsub' : (f V : ℤ) ≤ f W + ∑ e ∈ V \ W, (f {e} : ℤ) := by exact_mod_cast hsub
  have hmV : marg f {a} V = f {a} := by
    have := pc39_marg_le f hf a V
    unfold marg at this ⊢
    rw [← Finset.insert_eq] at this ⊢
    linarith
  have hYV : addSet T j ∪ col j ⊆ V := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
    · by_cases hb : x ∈ blockSet T j
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hb)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hb⟩)
  have := pc39_marg_anti f hf a _ _ hYV
  have := pc39_marg_le f hf a (addSet T j ∪ col j)
  linarith


theorem pc39_addSet_snoc {n k : ℕ} (L : List (Layer n k)) (x : Layer n k) (j : Fin k) :
    addSet (L ++ [x]) j = if x.color = j then insert x.add (addSet L j) else addSet L j := by
  unfold addSet
  by_cases hc : x.color = j
  · ext y; simp [List.filter_append, hc]
  · simp [List.filter_append, hc]

theorem pc39_addSet_take {n k : ℕ} (T : List (Layer n k)) (m : ℕ) (j : Fin k) :
    addSet (T.take m) j ⊆ addSet T j := by
  intro y hy
  unfold addSet at hy ⊢
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hy ⊢
  obtain ⟨x, ⟨hx, hc⟩, rfl⟩ := hy
  exact ⟨x, ⟨List.mem_of_mem_take hx, hc⟩, rfl⟩

theorem pc39_blockSet_take {n k : ℕ} (f : Finset (Fin n) → ℕ) (h : Fin n)
    (col : Fin k → Finset (Fin n)) (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (m : ℕ) (j : Fin k) : blockSet (T.take m) j ⊆ col j := by
  intro y hy
  unfold blockSet at hy
  rw [pc39_mem_foldr] at hy
  obtain ⟨s, hs, hys⟩ := hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
  obtain ⟨hxT, hc⟩ := List.mem_filter.1 hx
  obtain ⟨s, hs', rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take hxT)
  have := (hT s hs').2.1.1 hys
  simp only [decide_eq_true_eq] at hc
  rw [hc] at this
  exact (Finset.mem_sdiff.1 this).1

theorem pc39_defic_insert {n : ℕ} (f : Finset (Fin n) → ℕ) (hloop : ∀ e : Fin n, 0 < f {e})
    (a : Fin n) (Z : Finset (Fin n)) (hm : marg f {a} Z = (f {a} : ℤ)) :
    a ∉ Z ∧ defic f (insert a Z) = defic f Z := by
  have haZ : a ∉ Z := by
    intro ha
    unfold marg at hm
    rw [Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 ha)] at hm
    have := hloop a
    omega
  refine ⟨haZ, ?_⟩
  unfold marg at hm
  rw [← Finset.insert_eq] at hm
  unfold defic
  rw [Finset.sum_insert haZ]
  linarith

theorem pc39_claim {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (hpair : IsAddingPair f h T a j) (hR : IsBlockingSet f col T a j ∅)
    (hah : a ≠ h) (i' : ℕ) (hi' : i' < T.length) (ha : a ∈ (T[i']'hi').block) :
    ∀ (t : ℕ) (ht : t < i'), (T[t]'(ht.trans hi')).color = j →
      IsMinimalMinimizer
        (fun X => deficCond f X (addSet (T.take (t + 1)) j ∪ blockSet (T.take t) j))
        (insert a (col j) \ blockSet (T.take t) j)
        (T[t]'(ht.trans hi')).block := by
  intro t ht hc
  have htT : t < T.length := ht.trans hi'
  have h35 := pc39_lemma_3_5 f hf hloop S col hcol h hh T hT a j hpair hR
  obtain ⟨-, hB, -⟩ := hT t htT
  have htake : T.take (t + 1) = T.take t ++ [T[t]'htT] := by
    rw [List.take_add_one, List.getElem?_eq_getElem htT]; rfl
  have hC : insert (T[t]'htT).add (addSet (T.take t) (T[t]'htT).color ∪
      blockSet (T.take t) (T[t]'htT).color) =
      addSet (T.take (t + 1)) j ∪ blockSet (T.take t) j := by
    rw [htake, pc39_addSet_snoc, if_pos hc, hc, Finset.insert_union]
  unfold IsBlockingSet at hB
  rw [hC, hc] at hB
  set C := addSet (T.take (t + 1)) j ∪ blockSet (T.take t) j with hCdef
  set B := blockSet (T.take t) j
  obtain ⟨hRD, hmin, hminl⟩ := hB
  refine ⟨hRD.trans (Finset.sdiff_subset_sdiff (Finset.subset_insert _ _) le_rfl), ?_, hminl⟩
  intro X hX
  have hY : X.erase a ⊆ col j \ B := by
    intro y hy
    obtain ⟨hya, hyX⟩ := Finset.mem_erase.1 hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.1 (hX hyX)
    exact Finset.mem_sdiff.2 ⟨(Finset.mem_insert.1 hy1).resolve_left hya, hy2⟩
  have h1 := hmin _ hY
  by_cases haX : a ∈ X
  · have hsub : X.erase a ∪ C ⊆ addSet T j ∪ col j := by
      intro y hy
      rcases Finset.mem_union.1 hy with hy | hy
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.1 (hY hy)).1
      · rcases Finset.mem_union.1 hy with hy | hy
        · exact Finset.mem_union_left _ (pc39_addSet_take T _ j hy)
        · exact Finset.mem_union_right _ (pc39_blockSet_take f h col T hT t j hy)
    have hm : marg f {a} (X.erase a ∪ C) = (f {a} : ℤ) :=
      le_antisymm (pc39_marg_le f hf a _) (h35 ▸ pc39_marg_anti f hf a _ _ hsub)
    have hd := (pc39_defic_insert f hloop a _ hm).2
    have hXe : X ∪ C = insert a (X.erase a ∪ C) := by
      rw [← Finset.insert_union, Finset.insert_erase haX]
    simp only [deficCond] at h1 ⊢
    rw [hXe, hd]
    exact h1
  · rwa [Finset.erase_eq_of_notMem haX] at h1

theorem pc38_mem_foldr {n : ℕ} (l : List (Finset (Fin n))) (a : Fin n) :
    a ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, a ∈ s := by
  induction l with
  | nil => simp
  | cons s l ih => simp [ih]

theorem pc38_mem_blockSet {n k : ℕ} (T : List (Layer n k)) (j : Fin k) (x : Layer n k)
    (hx : x ∈ T) (hc : x.color = j) (a : Fin n) (ha : a ∈ x.block) : a ∈ blockSet T j := by
  unfold blockSet
  rw [pc38_mem_foldr]
  exact ⟨x.block, List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simp [hc]⟩, rfl⟩, ha⟩

theorem pc38_addSet_snoc {n k : ℕ} (L : List (Layer n k)) (x : Layer n k) (j : Fin k) :
    addSet (L ++ [x]) j = if x.color = j then insert x.add (addSet L j) else addSet L j := by
  unfold addSet
  by_cases hc : x.color = j
  · ext y; simp [List.filter_append, hc]
  · simp [List.filter_append, hc]

theorem pc38_claim {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (hpair : IsAddingPair f h T a j) (hR : IsBlockingSet f col T a j ∅)
    (hah : a ≠ h) (i' : ℕ) (hi' : i' < T.length) (ha : a ∈ (T[i']'hi').block) :
    ∀ (t : ℕ) (ht : t < i'), (T[t]'(ht.trans hi')).color = (T[i']'hi').color →
      IsMinimalMinimizer
        (fun X => deficCond f X
          (addSet (T.take (t + 1)) (T[i']'hi').color ∪ blockSet (T.take t) (T[i']'hi').color))
        ((col (T[i']'hi').color).erase a \ blockSet (T.take t) (T[i']'hi').color)
        (T[t]'(ht.trans hi')).block := by
  intro t ht hc
  have htl : t < T.length := ht.trans hi'
  obtain ⟨-, ⟨hRD, hRmin, hRminl⟩, -⟩ := hT t htl
  obtain ⟨-, ⟨hD', -, -⟩, -⟩ := hT i' hi'
  rw [hc] at hRD hRmin hRminl
  -- a is not in T[t].block: T[t].block ⊆ B^{<i'} while T[i'].block avoids it
  have hat : a ∉ (T[t]'htl).block := by
    intro hmem
    have h1 : a ∈ blockSet (T.take i') (T[i']'hi').color :=
      pc38_mem_blockSet _ _ (T[t]'htl)
        (by rw [List.mem_iff_getElem]; exact ⟨t, by simp; omega, by simp⟩) hc a hmem
    exact (Finset.mem_sdiff.1 (hD' ha)).2 h1
  have hset : addSet (T.take (t + 1)) (T[i']'hi').color ∪ blockSet (T.take t) (T[i']'hi').color
      = insert (T[t]'htl).add (addSet (T.take t) (T[i']'hi').color ∪
          blockSet (T.take t) (T[i']'hi').color) := by
    rw [List.take_add_one, List.getElem?_eq_getElem htl, Option.toList_some, pc38_addSet_snoc,
      if_pos hc, Finset.insert_union]
  simp only [hset]
  have hsub : (col (T[i']'hi').color).erase a \ blockSet (T.take t) (T[i']'hi').color ⊆
      col (T[i']'hi').color \ blockSet (T.take t) (T[i']'hi').color :=
    Finset.sdiff_subset_sdiff (Finset.erase_subset _ _) le_rfl
  refine ⟨?_, fun X hX => hRmin X (hX.trans hsub), hRminl⟩
  intro x hx
  have hx' := hRD hx
  rw [Finset.mem_sdiff] at hx' ⊢
  exact ⟨Finset.mem_erase.2 ⟨fun hxa => hat (hxa ▸ hx), hx'.1⟩, hx'.2⟩

theorem pc312_lem37 {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (hpair : IsAddingPair f h T a j) (hR : IsBlockingSet f col T a j ∅)
    (hah : a ≠ h) (i' : ℕ) (hi' : i' < T.length) (ha : a ∈ (T[i']'hi').block) :
    IsValidSeq f h (collapseColoring col a j (T[i']'hi').color) (T.take i') := by
  intro t ht
  have hti : t < i' := by simp at ht; omega
  have htT : t < T.length := hti.trans hi'
  have hget : (T.take i')[t]'ht = T[t]'htT := by simp
  have htk : (T.take i').take t = T.take t := by rw [List.take_take]; congr 1; omega
  rw [hget, htk]
  obtain ⟨hV1, hV2, hne⟩ := hT t htT
  refine ⟨hV1, ?_, hne⟩
  have htake : T.take (t + 1) = T.take t ++ [T[t]'htT] := by
    rw [List.take_add_one, List.getElem?_eq_getElem htT]; rfl
  have hC : insert (T[t]'htT).add (addSet (T.take t) (T[t]'htT).color ∪
      blockSet (T.take t) (T[t]'htT).color) =
      addSet (T.take (t + 1)) (T[t]'htT).color ∪ blockSet (T.take t) (T[t]'htT).color := by
    rw [htake, pc39_addSet_snoc, if_pos rfl, Finset.insert_union]
  unfold IsBlockingSet
  rw [hC]
  by_cases hcj : (T[t]'htT).color = j
  · have := pc39_claim f hf hloop S col hcol h hh T hT a j hpair hR hah i' hi' ha t hti hcj
    rw [hcj]
    unfold collapseColoring
    rw [if_pos rfl]
    exact this
  · by_cases hcj' : (T[t]'htT).color = (T[i']'hi').color
    · have := pc38_claim f hf hloop S col hcol h hh T hT a j hpair hR hah i' hi' ha t hti hcj'
      have hj : (T[i']'hi').color ≠ j := hcj' ▸ hcj
      rw [hcj']
      unfold collapseColoring
      rw [if_neg hj, if_pos rfl]
      exact this
    · unfold IsBlockingSet at hV2
      rw [hC] at hV2
      simp only [collapseColoring, if_neg hcj, if_neg hcj']
      exact hV2

-- corollary-3-10 (accepted proof)
theorem pc312_cor310 {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (hpair : IsAddingPair f h T a j) (hR : IsBlockingSet f col T a j ∅)
    (hah : a ≠ h) (i' : ℕ) (hi' : i' < T.length) (ha : a ∈ (T[i']'hi').block) :
    IsAddingPair f h (T.take i') (T[i']'hi').add (T[i']'hi').color := (hT i' hi').1

theorem pc312_validSeq_snoc {n k : ℕ} (f : Finset (Fin n) → ℕ) (h : Fin n)
    (col : Fin k → Finset (Fin n)) (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (R : Finset (Fin n)) (hpair : IsAddingPair f h T a j)
    (hR : IsBlockingSet f col T a j R) (hne : R.Nonempty) :
    IsValidSeq f h col (T ++ [(⟨a, j, R⟩ : Layer n k)]) := by
  intro t ht
  simp only [List.length_append, List.length_singleton] at ht
  rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht' | rfl
  · have e1 : (T ++ [(⟨a, j, R⟩ : Layer n k)]).take t = T.take t := List.take_append_of_le_length ht'.le
    have e2 : (T ++ [(⟨a, j, R⟩ : Layer n k)])[t]'(by simp; omega) = T[t]'ht' := List.getElem_append_left ht'
    rw [e1, e2]
    exact hT t ht'
  · have e1 : (T ++ [(⟨a, j, R⟩ : Layer n k)]).take T.length = T := by simp
    have e2 : (T ++ [(⟨a, j, R⟩ : Layer n k)])[T.length]'(by simp) = ⟨a, j, R⟩ := by simp
    rw [e1, e2]
    exact ⟨hpair, hR, hne⟩

theorem pc312_step6 {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (hloop : ∀ e : Fin n, 0 < f {e}) (S : Finset (Fin n)) (h : Fin n) (hh : h ∉ S)
    (col : Fin k → Finset (Fin n)) (T : List (Layer n k)) (a : Fin n) (j : Fin k)
    (out : Outcome n k) (hs : Step6 f h col T a j out) :
    IsValidColoring f S col → IsValidSeq f h col T → IsAddingPair f h T a j →
      (∀ col' T', out = .next col' T' → IsValidColoring f S col' ∧ IsValidSeq f h col' T') ∧
        ∀ col', out = .done col' → IsValidColoring f (insert h S) col' := by
  induction hs with
  | build col T a j R hR hne =>
    intro hcol hT hpair
    refine ⟨fun c T' he => ?_, fun c he => (by cases he)⟩
    cases he
    exact ⟨hcol, pc312_validSeq_snoc f h col T hT a j R hpair hR hne⟩
  | finish col T a j hR hah =>
    intro hcol hT hpair
    refine ⟨fun c T' he => (by cases he), fun c he => ?_⟩
    cases he
    exact (pc312_cor36 f hf hloop S col hcol h hh T hT a j hpair hR).1 hah
  | collapse col T a j i' hi' out hR hah ha _ ih =>
    intro hcol hT hpair
    exact ih ((pc312_cor36 f hf hloop S col hcol h hh T hT a j hpair hR).2 hah i' hi' ha)
      (pc312_lem37 f hf hloop S col hcol h hh T hT a j hpair hR hah i' hi' ha)
      (pc312_cor310 f hf hloop S col hcol h hh T hT a j hpair hR hah i' hi' ha)

-- lemma-3-4 (accepted proof)
theorem pc34_mem_foldr {n : ℕ} (l : List (Finset (Fin n))) (a : Fin n) :
    a ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, a ∈ s := by
  induction l with
  | nil => simp
  | cons s l ih => simp [ih]

theorem pc34_addSet_snoc {n k : ℕ} (L : List (Layer n k)) (x : Layer n k) (j : Fin k) :
    addSet (L ++ [x]) j = if x.color = j then insert x.add (addSet L j) else addSet L j := by
  unfold addSet
  by_cases hc : x.color = j
  · ext y; simp [List.filter_append, hc]
  · simp [List.filter_append, hc]

theorem pc34_blockSet_snoc {n k : ℕ} (L : List (Layer n k)) (x : Layer n k) (j : Fin k) :
    blockSet (L ++ [x]) j = if x.color = j then blockSet L j ∪ x.block else blockSet L j := by
  unfold blockSet
  by_cases hc : x.color = j
  · ext y
    simp only [hc, if_true, Finset.mem_union, pc34_mem_foldr]
    simp [List.filter_append, hc, or_comm]
  · simp [List.filter_append, hc]

theorem pc34_step {n k : ℕ} (f : Finset (Fin n) → ℕ) (hloop : ∀ e : Fin n, 0 < f {e})
    (col : Fin k → Finset (Fin n)) (h : Fin n) (L : List (Layer n k)) (x : Layer n k)
    (hadd : IsAddingPair f h L x.add x.color)
    (hblk : IsBlockingSet f col L x.add x.color x.block) (hne : x.block.Nonempty)
    (ih : defic f (addSet L x.color ∪ blockSet L x.color) ≤ -((addSet L x.color).card : ℤ)) :
    defic f (addSet (L ++ [x]) x.color ∪ blockSet (L ++ [x]) x.color) ≤
      -((addSet (L ++ [x]) x.color).card : ℤ) := by
  rw [pc34_addSet_snoc, pc34_blockSet_snoc, if_pos rfl, if_pos rfl]
  set A := addSet L x.color
  set U := A ∪ blockSet L x.color with hU
  have hpa := hadd.2
  unfold marg at hpa
  rw [← hU] at hpa
  have hl := hloop x.add
  have haU : x.add ∉ U := by
    intro ha
    rw [Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 ha)] at hpa
    omega
  have haA : x.add ∉ A := fun ha => haU (Finset.mem_union_left _ ha)
  rw [← Finset.insert_eq] at hpa
  have hdi : defic f (insert x.add U) = defic f U := by
    unfold defic
    rw [Finset.sum_insert haU]
    linarith
  -- the minimizer value is ≤ value at ∅ = 0, and ≠ 0 by minimality
  have h0 : deficCond f x.block (insert x.add U) ≤ deficCond f ∅ (insert x.add U) :=
    hblk.2.1 ∅ (Finset.empty_subset _)
  have hz : deficCond f ∅ (insert x.add U) = 0 := by simp [deficCond]
  have hneq : deficCond f x.block (insert x.add U) ≠ 0 := by
    intro heq
    have := hblk.2.2 ∅ (Finset.empty_subset _) (by
      show deficCond f ∅ (insert x.add U) = deficCond f x.block (insert x.add U)
      rw [hz, heq])
    exact hne.ne_empty this.symm
  have hlt : deficCond f x.block (insert x.add U) ≤ -1 := by
    rw [hz] at h0; omega
  unfold deficCond at hlt
  have hset : insert x.add A ∪ (blockSet L x.color ∪ x.block) = x.block ∪ insert x.add U := by
    ext y; simp [hU]; tauto
  rw [hset, Finset.card_insert_of_notMem haA]
  push_cast
  linarith

theorem pc34_prefix {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf0 : f ∅ = 0) (hloop : ∀ e : Fin n, 0 < f {e})
    (col : Fin k → Finset (Fin n)) (h : Fin n)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T) (j : Fin k) :
    ∀ t ≤ T.length, defic f (addSet (T.take t) j ∪ blockSet (T.take t) j) ≤
      -((addSet (T.take t) j).card : ℤ) := by
  intro t
  induction t with
  | zero => intro _; simp [addSet, blockSet, defic, hf0]
  | succ t ih =>
    intro ht
    have ht' : t < T.length := ht
    have ih := ih ht'.le
    rw [List.take_succ_eq_append_getElem ht']
    obtain ⟨hadd, hblk, hne⟩ := hT t ht'
    by_cases hc : (T[t]'ht').color = j
    · subst hc
      exact pc34_step f hloop col h _ _ hadd hblk hne ih
    · rw [pc34_addSet_snoc, pc34_blockSet_snoc, if_neg hc, if_neg hc]
      exact ih


theorem pc34_marg_le {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (a : Fin n) (Y : Finset (Fin n)) : marg f {a} Y ≤ f {a} := by
  unfold marg
  have := hf.2.2 Y {a}
  rw [Finset.union_comm] at this
  have h0 : f (Y ∩ {a}) ≥ 0 := Nat.zero_le _
  omega

theorem pc34_card_prefix {n k : ℕ} (f : Finset (Fin n) → ℕ)
    (col : Fin k → Finset (Fin n)) (h : Fin n)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T) (j : Fin k) :
    ∀ t ≤ T.length, (addSet (T.take t) j).card ≤ (blockSet (T.take t) j).card ∧
      blockSet (T.take t) j ⊆ col j := by
  intro t
  induction t with
  | zero => intro _; simp [addSet, blockSet]
  | succ t ih =>
    intro ht
    have ht' : t < T.length := ht
    obtain ⟨ih1, ih2⟩ := ih ht'.le
    rw [List.take_succ_eq_append_getElem ht', pc34_addSet_snoc, pc34_blockSet_snoc]
    obtain ⟨_, hblk, hne⟩ := hT t ht'
    by_cases hc : (T[t]'ht').color = j
    · rw [if_pos hc, if_pos hc]
      have hsub := hblk.1
      rw [hc] at hsub
      have hdis : Disjoint (blockSet (T.take t) j) (T[t]'ht').block := by
        rw [Finset.disjoint_right]
        intro y hy
        exact (Finset.mem_sdiff.1 (hsub hy)).2
      refine ⟨?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hdis]
        have := Finset.card_insert_le (T[t]'ht').add (addSet (T.take t) j)
        have := hne.card_pos
        omega
      · intro y hy
        rcases Finset.mem_union.1 hy with hy | hy
        · exact ih2 hy
        · exact (Finset.mem_sdiff.1 (hsub hy)).1
    · rw [if_neg hc, if_neg hc]
      exact ⟨ih1, ih2⟩

theorem pc34_blockSet_sub {n k : ℕ} (T : List (Layer n k)) (j : Fin k) :
    blockSet T j ⊆ blockUnion T := by
  intro y hy
  unfold blockSet at hy
  unfold blockUnion
  rw [pc34_mem_foldr] at hy ⊢
  obtain ⟨s, hs, hys⟩ := hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
  exact ⟨x.block, List.mem_map.2 ⟨x, (List.mem_filter.1 hx).1, rfl⟩, hys⟩

theorem pc34_chi {n : ℕ} (f : Finset (Fin n) → ℕ) (U : Finset (Fin n)) (hU : 0 < f U) :
    (∑ e : Fin n, ((f {e} : ℤ) - marg f {e} U)) ≤ (chiCirc f : ℤ) * (f U : ℤ) := by
  have h1 : ⌈(((∑ e : Fin n, ((f {e} : ℤ) - marg f {e} U) : ℤ) : ℚ) / (f U : ℚ))⌉₊ ≤ chiCirc f :=
    Finset.le_sup (f := fun T => ⌈(((∑ e : Fin n, ((f {e} : ℤ) - marg f {e} T) : ℤ) : ℚ) /
      (f T : ℚ))⌉₊) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hU⟩)
  have h2 := Nat.le_ceil ((((∑ e : Fin n, ((f {e} : ℤ) - marg f {e} U) : ℤ) : ℚ) / (f U : ℚ)))
  have h3 : (((∑ e : Fin n, ((f {e} : ℤ) - marg f {e} U) : ℤ) : ℚ) / (f U : ℚ)) ≤
      (chiCirc f : ℚ) := le_trans h2 (by exact_mod_cast h1)
  have hpos : (0 : ℚ) < (f U : ℚ) := by exact_mod_cast hU
  rw [div_le_iff₀ hpos] at h3
  exact_mod_cast h3

theorem pc31_lem34 {n : ℕ} (d k : ℕ) (f : Finset (Fin n) → ℕ) (hf : IsDPolymatroid d f)
    (hloop : ∀ e : Fin n, 0 < f {e})
    (hk : (k : ℤ) = (2 * (d : ℤ) - 1) * (chiCirc f : ℤ) - (2 * (d : ℤ) - 2))
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S) (T : List (Layer n k)) (hT : IsValidSeq f h col T) :
    ∃ (a : Fin n) (j : Fin k), PolymatroidCover.IsAddingPair f h T a j := by
  obtain ⟨hp, hd⟩ := hf
  by_contra hno
  push Not at hno
  have hd1 : (1 : ℤ) ≤ d := by have := hd h; have := hloop h; omega
  -- χ° ≥ 1 from T = univ
  have hfu : 0 < f Finset.univ := lt_of_lt_of_le (hloop h) (hp.2.1 _ _ (Finset.subset_univ _))
  have hc1 : (1 : ℤ) ≤ chiCirc f := by
    have := pc34_chi f Finset.univ hfu
    have hz : ∀ e : Fin n, marg f {e} Finset.univ = 0 := by
      intro e; simp [marg, Finset.union_eq_right.2 (Finset.subset_univ ({e} : Finset (Fin n)))]
    simp only [hz, sub_zero] at this
    have hs : (f {h} : ℤ) ≤ ∑ e : Fin n, (f {e} : ℤ) :=
      Finset.single_le_sum (f := fun e => (f {e} : ℤ)) (fun e _ => by positivity)
        (Finset.mem_univ h)
    have hl : (0 : ℤ) < f {h} := by exact_mod_cast hloop h
    by_contra hlt
    push Not at hlt
    have h0 : (chiCirc f : ℤ) = 0 := by omega
    rw [h0, zero_mul] at this
    linarith
  set c : ℤ := (chiCirc f : ℤ) with hc
  have hk1 : (1 : ℤ) ≤ k := by rw [hk]; nlinarith
  set Z : Finset (Fin n) := insert h (Finset.univ.biUnion (fun j => blockSet T j)) with hZ
  have hBcol : ∀ j, blockSet T j ⊆ col j := by
    intro j
    have := (pc34_card_prefix f col h T hT j T.length le_rfl).2
    rwa [List.take_length] at this
  have hZcard : (Z.card : ℤ) = (∑ j : Fin k, ((blockSet T j).card : ℤ)) + 1 := by
    have hhn : h ∉ Finset.univ.biUnion (fun j => blockSet T j) := by
      intro hm
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 hm
      apply hh
      rw [← hcol.2.1]
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hBcol j hj⟩
    rw [hZ, Finset.card_insert_of_notMem hhn, Finset.card_biUnion]
    · push_cast; ring
    · intro i _ j _ hij
      exact Disjoint.mono (hBcol i) (hBcol j) (hcol.1 i j hij)
  have hper : ∀ j : Fin k, (Z.card : ℤ) ≤ (k : ℤ) * ((blockSet T j).card : ℤ) := by
    intro j
    set A := addSet T j
    set B := blockSet T j
    set U := A ∪ B with hUdef
    have hU : U.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hU0
      apply hno h j ⟨Or.inr rfl, ?_⟩
      rw [← hUdef, hU0]
      simp [marg, hp.1]
    obtain ⟨u0, hu0⟩ := hU
    have hFpos : 0 < f U :=
      lt_of_lt_of_le (hloop u0) (hp.2.1 _ _ (Finset.singleton_subset_iff.2 hu0))
    have hchi := pc34_chi f U hFpos
    have hg0 : ∀ e, (0 : ℤ) ≤ (f {e} : ℤ) - marg f {e} U := fun e => by
      have := pc34_marg_le f hp e U; linarith
    have h1 : ∑ e ∈ U ∪ Z, ((f {e} : ℤ) - marg f {e} U) ≤
        ∑ e : Fin n, ((f {e} : ℤ) - marg f {e} U) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => hg0 e)
    have h2 : ∑ e ∈ U ∪ Z, ((f {e} : ℤ) - marg f {e} U) =
        ∑ e ∈ U, ((f {e} : ℤ) - marg f {e} U) + ∑ e ∈ Z \ U, ((f {e} : ℤ) - marg f {e} U) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
    have h3 : ∑ e ∈ U, ((f {e} : ℤ) - marg f {e} U) = ∑ e ∈ U, (f {e} : ℤ) := by
      apply Finset.sum_congr rfl
      intro e he
      have : ({e} : Finset (Fin n)) ∪ U = U := Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 he)
      simp [marg, this]
    have h4 : ((Z \ U).card : ℤ) ≤ ∑ e ∈ Z \ U, ((f {e} : ℤ) - marg f {e} U) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      apply Finset.sum_le_sum
      intro e he
      have heZ := (Finset.mem_sdiff.1 he).1
      have hor : e ∈ blockUnion T ∨ e = h := by
        rcases Finset.mem_insert.1 heZ with rfl | hm
        · exact Or.inr rfl
        · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hm
          exact Or.inl (pc34_blockSet_sub T i hi)
      have hne : marg f {e} U ≠ (f {e} : ℤ) := fun heq => hno e j ⟨hor, heq⟩
      have := pc34_marg_le f hp e U
      push_cast
      omega
    have h5 : (Z.card : ℤ) ≤ ((Z \ U).card : ℤ) + (U.card : ℤ) := by
      have := Finset.card_le_card_sdiff_add_card (s := Z) (t := U)
      exact_mod_cast this
    have h33 : (f U : ℤ) ≤ (∑ e ∈ U, (f {e} : ℤ)) - (A.card : ℤ) := by
      have := pc34_prefix f hp.1 hloop col h T hT j T.length le_rfl
      rw [List.take_length] at this
      unfold defic at this
      linarith
    have hsd : (∑ e ∈ U, (f {e} : ℤ)) ≤ (d : ℤ) * (U.card : ℤ) := by
      have := Finset.sum_le_card_nsmul U (fun e => (f {e} : ℤ)) (d : ℤ)
        (fun e _ => by exact_mod_cast hd e)
      simpa [nsmul_eq_mul, mul_comm] using this
    have hUc : (U.card : ℤ) ≤ (A.card : ℤ) + (B.card : ℤ) := by
      exact_mod_cast Finset.card_union_le A B
    have hAB : (A.card : ℤ) ≤ (B.card : ℤ) := by
      have := (pc34_card_prefix f col h T hT j T.length le_rfl).1
      rw [List.take_length] at this
      exact_mod_cast this
    have hc0 : (0 : ℤ) ≤ c - 1 := by linarith
    have hd0 : (0 : ℤ) ≤ (d : ℤ) - 1 := by linarith
    have m1 := mul_le_mul_of_nonneg_left h33 hc0
    have m2 := mul_le_mul_of_nonneg_left hsd hc0
    have m3 := mul_le_mul_of_nonneg_left hUc (mul_nonneg hc0 (by linarith : (0 : ℤ) ≤ d))
    have m4 := mul_le_mul_of_nonneg_left hAB (mul_nonneg hc0 hd0)
    rw [hk]
    nlinarith
  have hsum : ∑ _j : Fin k, (Z.card : ℤ) ≤ ∑ j : Fin k, (k : ℤ) * ((blockSet T j).card : ℤ) :=
    Finset.sum_le_sum (fun j _ => hper j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum] at hsum
  simp only [nsmul_eq_mul] at hsum
  nlinarith

-- lemma-3-13 (accepted proof; shared helpers above)
-- lemma-3-11 (accepted proof)
theorem pc311_mem_foldr {n : ℕ} (l : List (Finset (Fin n))) (a : Fin n) :
    a ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, a ∈ s := by
  induction l with
  | nil => simp
  | cons s l ih => simp [ih]

theorem pc311_mem_blockSet {n k : ℕ} (T : List (Layer n k)) (j : Fin k) (x : Layer n k)
    (hx : x ∈ T) (hc : x.color = j) (a : Fin n) (ha : a ∈ x.block) : a ∈ blockSet T j := by
  unfold blockSet
  rw [pc311_mem_foldr]
  exact ⟨x.block, List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simp [hc]⟩, rfl⟩, ha⟩

theorem pc311_submod {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (Q X Y : Finset (Fin n)) :
    deficCond f (X ∩ Y) Q + deficCond f (X ∪ Y) Q ≤ deficCond f X Q + deficCond f Y Q := by
  unfold deficCond defic
  have h1 : (X ∪ Q) ∩ (Y ∪ Q) = X ∩ Y ∪ Q := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto
  have h2 : (X ∪ Q) ∪ (Y ∪ Q) = X ∪ Y ∪ Q := by
    ext x; simp only [Finset.mem_union]; tauto
  have hs := hf.2.2 (X ∪ Q) (Y ∪ Q)
  rw [h1, h2] at hs
  have hsum := Finset.sum_union_inter (s₁ := X ∪ Q) (s₂ := Y ∪ Q) (f := fun e => (f {e} : ℤ))
  rw [h1, h2] at hsum
  have hs' : (f (X ∩ Y ∪ Q) : ℤ) + f (X ∪ Y ∪ Q) ≤ f (X ∪ Q) + f (Y ∪ Q) := by exact_mod_cast hs
  linarith

theorem pc313_lem311 {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T)
    (a : Fin n) (j : Fin k) (hpair : IsAddingPair f h T a j) (hR : IsBlockingSet f col T a j ∅)
    (hah : a ≠ h) (i' : ℕ) (hi' : i' < T.length) (ha : a ∈ (T[i']'hi').block)
    (R' : Finset (Fin n))
    (hR' : IsBlockingSet f (collapseColoring col a j (T[i']'hi').color) (T.take i')
      (T[i']'hi').add (T[i']'hi').color R') :
    R'.card < (T[i']'hi').block.card := by
  set L := T[i']'hi' with hL
  -- j ≠ c(T^{i'}): otherwise a ∈ B_j and f(a | A_j ∪ B_j) = 0 < f(a)
  have hjj : L.color ≠ j := by
    intro hc
    have hmem : a ∈ addSet T j ∪ blockSet T j :=
      Finset.mem_union_right _ (pc311_mem_blockSet T j L (List.getElem_mem hi') hc a ha)
    have h2 := hpair.2
    unfold marg at h2
    rw [Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 hmem)] at h2
    have := hloop a
    omega
  have hcolj : collapseColoring col a j L.color L.color = (col L.color).erase a := by
    simp [collapseColoring, hjj]
  obtain ⟨-, ⟨hBD, hBmin, -⟩, -⟩ := hT i' hi'
  obtain ⟨hRD, hRmin, hRminl⟩ := hR'
  rw [hcolj] at hRD hRmin
  set g := fun X => deficCond f X (insert L.add (addSet (T.take i') L.color ∪
    blockSet (T.take i') L.color)) with hg
  set D := col L.color \ blockSet (T.take i') L.color with hD
  have hD' : (col L.color).erase a \ blockSet (T.take i') L.color ⊆ D :=
    Finset.sdiff_subset_sdiff (Finset.erase_subset _ _) le_rfl
  have hsm := pc311_submod f hf (insert L.add (addSet (T.take i') L.color ∪
    blockSet (T.take i') L.color)) R' L.block
  have h1 : g L.block ≤ g (R' ∪ L.block) :=
    hBmin _ (Finset.union_subset (hRD.trans hD') hBD)
  have h2 : g R' ≤ g (R' ∩ L.block) :=
    hRmin _ ((Finset.inter_subset_left).trans hRD)
  have heq : R' ∩ L.block = R' :=
    hRminl _ Finset.inter_subset_left (by simp only [hg] at h1 h2 ⊢; linarith)
  have hsub : R' ⊆ L.block.erase a := by
    intro x hx
    have hxB : x ∈ L.block := by
      rw [← heq] at hx; exact (Finset.mem_inter.1 hx).2
    have hxa : x ≠ a := by
      intro hxa
      have := hRD hx
      simp [hxa] at this
    exact Finset.mem_erase.2 ⟨hxa, hxB⟩
  calc R'.card ≤ (L.block.erase a).card := Finset.card_le_card hsub
    _ < L.block.card := Finset.card_erase_lt_of_mem ha

theorem pc313_step6_shape {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (hloop : ∀ e : Fin n, 0 < f {e}) (S : Finset (Fin n)) (h : Fin n) (hh : h ∉ S)
    (col : Fin k → Finset (Fin n)) (T : List (Layer n k)) (a : Fin n) (j : Fin k)
    (out : Outcome n k) (hs : Step6 f h col T a j out) :
    IsValidColoring f S col → IsValidSeq f h col T → IsAddingPair f h T a j →
      ∀ col' T', out = .next col' T' →
        (∃ R, IsBlockingSet f col T a j R ∧ T' = T ++ [(⟨a, j, R⟩ : Layer n k)]) ∨
        (∃ (i : ℕ) (hi : i < T.length) (L : Layer n k),
          T' = T.take i ++ [L] ∧ L.block.card < (T[i]'hi).block.card) := by
  induction hs with
  | build col T a j R hR hne =>
    intro _ _ _ c T' he
    cases he
    exact Or.inl ⟨R, hR, rfl⟩
  | finish col T a j hR hah =>
    intro _ _ _ c T' he
    cases he
  | collapse col T a j i' hi' out hR hah ha hs' ih =>
    intro hcol hT hpair c T' he
    have hcol' := (pc312_cor36 f hf hloop S col hcol h hh T hT a j hpair hR).2 hah i' hi' ha
    have hT' := pc312_lem37 f hf hloop S col hcol h hh T hT a j hpair hR hah i' hi' ha
    have hp' := pc312_cor310 f hf hloop S col hcol h hh T hT a j hpair hR hah i' hi' ha
    right
    rcases ih hcol' hT' hp' c T' he with ⟨R, hRb, hR'⟩ | ⟨i, hi, L, hT'eq, hlt⟩
    · exact ⟨i', hi', ⟨(T[i']'hi').add, (T[i']'hi').color, R⟩, hR',
        pc313_lem311 f hf hloop S col hcol h hh T hT a j hpair hR hah i' hi' ha R hRb⟩
    · have hi2 : i < i' := by simp at hi; omega
      refine ⟨i, by omega, L, ?_, ?_⟩
      · rw [hT'eq, List.take_take, Nat.min_eq_left hi2.le]
      · simpa using hlt

def pc313_phi : ℕ → List ℕ → ℕ
  | _, [] => 0
  | r, b :: bs => 2 ^ (r - b) + pc313_phi (r - b) bs

theorem pc313_phi_lt (bs : List ℕ) (hpos : ∀ b ∈ bs, 1 ≤ b) :
    ∀ r, bs.sum ≤ r → pc313_phi r bs < 2 ^ r := by
  induction bs with
  | nil => intro r _; simp [pc313_phi]
  | cons b bs ih =>
    intro r hr
    simp only [List.sum_cons] at hr
    have hb := hpos b (by simp)
    have := ih (fun x hx => hpos x (by simp [hx])) (r - b) (by omega)
    simp only [pc313_phi]
    have h2 : 2 ^ (r - b) * 2 ≤ 2 ^ r := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

theorem pc313_phi_snoc (bs : List ℕ) (b : ℕ) :
    ∀ r, pc313_phi r bs < pc313_phi r (bs ++ [b]) := by
  induction bs with
  | nil => intro r; simp [pc313_phi]
  | cons c bs ih => intro r; simp only [List.cons_append, pc313_phi]; have := ih (r - c); omega

theorem pc313_phi_cut (bs : List ℕ) (hpos : ∀ b ∈ bs, 1 ≤ b) :
    ∀ r i (hi : i < bs.length) b', bs.sum ≤ r → b' < bs[i] →
      pc313_phi r bs < pc313_phi r (bs.take i ++ [b']) := by
  induction bs with
  | nil => intro r i hi; simp at hi
  | cons c bs ih =>
    intro r i hi b' hr hb'
    simp only [List.sum_cons] at hr
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hb'
      have := pc313_phi_lt bs (fun x hx => hpos x (by simp [hx])) (r - c) (by omega)
      simp only [List.take_zero, List.nil_append, pc313_phi]
      have h2 : 2 ^ (r - c) * 2 ≤ 2 ^ (r - b') := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    | succ i =>
      simp only [List.getElem_cons_succ] at hb'
      simp only [List.take_succ_cons, List.cons_append, pc313_phi]
      have := ih (fun x hx => hpos x (by simp [hx])) (r - c) i (by simpa using hi) b' (by omega) hb'
      omega

theorem pc313_sum_le {n k : ℕ} (f : Finset (Fin n) → ℕ) (S : Finset (Fin n)) (h : Fin n)
    (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col) (T : List (Layer n k))
    (hT : IsValidSeq f h col T) : (T.map (fun x => x.block.card)).sum ≤ n := by
  have hsub : ∀ t (ht : t < T.length),
      (T[t]'ht).block ⊆ col (T[t]'ht).color \ blockSet (T.take t) (T[t]'ht).color :=
    fun t ht => (hT t ht).2.1.1
  have hcolsub : ∀ y ∈ T, y.block ⊆ col y.color := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.1 hy
    exact (hsub s hs).trans Finset.sdiff_subset
  have key : ∀ t ≤ T.length,
      ((T.take t).map (fun x => x.block.card)).sum = (blockUnion (T.take t)).card := by
    intro t
    induction t with
    | zero => intro _; simp [blockUnion]
    | succ t ih =>
      intro ht
      have htT : t < T.length := by omega
      have htake : T.take (t + 1) = T.take t ++ [T[t]'htT] := by
        rw [List.take_add_one, List.getElem?_eq_getElem htT]; rfl
      have hU : blockUnion (T.take t ++ [T[t]'htT]) =
          blockUnion (T.take t) ∪ (T[t]'htT).block := by
        ext e
        simp only [blockUnion, pc36_mem_foldr, Finset.mem_union, List.map_append,
          List.map_singleton, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨s, hs | rfl, he⟩
          · exact Or.inl ⟨s, hs, he⟩
          · exact Or.inr he
        · rintro (⟨s, hs, he⟩ | he)
          · exact ⟨s, Or.inl hs, he⟩
          · exact ⟨_, Or.inr rfl, he⟩
      have hdisj : Disjoint (blockUnion (T.take t)) (T[t]'htT).block := by
        rw [Finset.disjoint_left]
        intro e he hex
        unfold blockUnion at he
        rw [pc36_mem_foldr] at he
        obtain ⟨s, hs, hes⟩ := he
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
        have hxD := hsub t htT hex
        rw [Finset.mem_sdiff] at hxD
        by_cases hc : y.color = (T[t]'htT).color
        · exact hxD.2 (pc36_mem_blockSet (T.take t) _ y hy hc e hes)
        · have h1 := hcolsub y (List.mem_of_mem_take hy) hes
          exact Finset.disjoint_left.1 (hcol.1 _ _ hc) h1 hxD.1
      rw [htake, hU, Finset.card_union_of_disjoint hdisj, List.map_append, List.sum_append,
        ih (by omega)]
      simp
  have := key T.length le_rfl
  rw [List.take_length] at this
  rw [this]
  calc (blockUnion T).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

theorem pc31_lem313 {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f) (hloop : ∀ e : Fin n, 0 < f {e})
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S)
    (m : ℕ) (cols : ℕ → Fin k → Finset (Fin n)) (Ts : ℕ → List (Layer n k))
    (h0 : cols 0 = col ∧ Ts 0 = [])
    (hrun : ∀ i < m, Iter f h (cols i) (Ts i) (.next (cols (i + 1)) (Ts (i + 1)))) :
    m < 2 ^ n := by
  have inv : ∀ i ≤ m, IsValidColoring f S (cols i) ∧ IsValidSeq f h (cols i) (Ts i) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨h0.1 ▸ hcol, ?_⟩
      intro t ht
      simp [h0.2] at ht
    | succ i ih =>
      intro hi
      obtain ⟨hc, hT⟩ := ih (by omega)
      obtain ⟨a, j, hpair, hs⟩ := hrun i (by omega)
      exact (pc312_step6 f hf hloop S h hh _ _ a j _ hs hc hT hpair).1 _ _ rfl
  let w : ℕ → List ℕ := fun i => (Ts i).map (fun x => x.block.card)
  have hpos : ∀ i ≤ m, ∀ b ∈ w i, 1 ≤ b := by
    intro i hi b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hx
    exact Finset.card_pos.2 ((inv i hi).2 t ht).2.2
  have hsum : ∀ i ≤ m, (w i).sum ≤ n := fun i hi =>
    pc313_sum_le f S h (cols i) (inv i hi).1 (Ts i) (inv i hi).2
  have hstep : ∀ i < m, pc313_phi n (w i) < pc313_phi n (w (i + 1)) := by
    intro i hi
    obtain ⟨hc, hT⟩ := inv i hi.le
    obtain ⟨a, j, hpair, hs⟩ := hrun i hi
    rcases pc313_step6_shape f hf hloop S h hh _ _ a j _ hs hc hT hpair _ _ rfl with
      ⟨R, -, he⟩ | ⟨t, ht, L, he, hlt⟩
    · simp only [w, he, List.map_append, List.map_singleton]
      exact pc313_phi_snoc _ _ n
    · simp only [w, he, List.map_append, List.map_singleton, List.map_take]
      exact pc313_phi_cut _ (hpos i hi.le) n t (by simpa [w] using ht) _ (hsum i hi.le)
        (by simpa [w] using hlt)
  have hge : ∀ i ≤ m, i ≤ pc313_phi n (w i) := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih => intro hi; have := ih (by omega); have := hstep i (by omega); omega
  have := pc313_phi_lt (w m) (hpos m le_rfl) n (hsum m le_rfl)
  have := hge m le_rfl
  omega

theorem pc31_minmin {n : ℕ} (g : Finset (Fin n) → ℤ) (D : Finset (Fin n)) :
    ∃ R, IsMinimalMinimizer g D R := by
  obtain ⟨R0, hR0, hmin⟩ := D.powerset.exists_min_image g ⟨∅, by simp⟩
  obtain ⟨R, hR, hcard⟩ := (D.powerset.filter (fun X => g X = g R0)).exists_min_image
    Finset.card ⟨R0, by simp [Finset.mem_powerset.1 hR0]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hR hcard
  refine ⟨R, hR.1, fun X hX => hR.2 ▸ hmin X (Finset.mem_powerset.2 hX), fun X hX hg => ?_⟩
  exact Finset.eq_of_subset_of_card_le hX (hcard X ⟨hX.trans hR.1, hg.trans hR.2⟩)

theorem pc31_step6 {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (hloop : ∀ e : Fin n, 0 < f {e}) (S : Finset (Fin n)) (h : Fin n) (hh : h ∉ S) :
    ∀ (L : ℕ) (col : Fin k → Finset (Fin n)) (T : List (Layer n k)) (a : Fin n) (j : Fin k),
      T.length = L → IsValidColoring f S col → IsValidSeq f h col T → IsAddingPair f h T a j →
      ∃ out, Step6 f h col T a j out := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro col T a j hL hcol hT hpair
  obtain ⟨R, hR⟩ := pc31_minmin (fun X => deficCond f X (insert a (addSet T j ∪ blockSet T j)))
    (col j \ blockSet T j)
  rcases R.eq_empty_or_nonempty with rfl | hne
  · by_cases hah : a = h
    · exact ⟨_, Step6.finish col T a j hR hah⟩
    · have hmem : a ∈ blockUnion T := hpair.1.resolve_right hah
      unfold blockUnion at hmem
      obtain ⟨s, hs, has⟩ := (pc36_mem_foldr _ a).1 hmem
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
      obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.1 hx
      obtain ⟨out, hout⟩ := ih i' (hL ▸ hi') _ (T.take i') _ _ (by simp; omega)
        ((pc312_cor36 f hf hloop S col hcol h hh T hT a j hpair hR).2 hah i' hi' has)
        (pc312_lem37 f hf hloop S col hcol h hh T hT a j hpair hR hah i' hi' has)
        (pc312_cor310 f hf hloop S col hcol h hh T hT a j hpair hR hah i' hi' has)
      exact ⟨out, Step6.collapse col T a j i' hi' out hR hah has hout⟩
  · exact ⟨_, Step6.build col T a j R hR hne⟩

theorem solution {n : ℕ} (d k : ℕ) (f : Finset (Fin n) → ℕ) (hf : PolymatroidCover.IsDPolymatroid d f)
    (hloop : ∀ e : Fin n, 0 < f {e})
    (hk : (k : ℤ) = (2 * (d : ℤ) - 1) * (PolymatroidCover.chiCirc f : ℤ) - (2 * (d : ℤ) - 2))
    (S : Finset (Fin n)) (hS : ∃ col : Fin k → Finset (Fin n), PolymatroidCover.IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S) :
    ∃ col' : Fin k → Finset (Fin n), PolymatroidCover.IsValidColoring f (insert h S) col' := by
  classical
  obtain ⟨col, hcol⟩ := hS
  have hp : IsPolymatroid f := hf.1
  by_contra hno
  -- one non-returning iteration from every invariant state
  have hnext : ∀ (c : Fin k → Finset (Fin n)) (T : List (Layer n k)),
      IsValidColoring f S c → IsValidSeq f h c T →
      ∃ c' T', Iter f h c T (.next c' T') := by
    intro c T hc hT
    obtain ⟨a, j, hpair⟩ := pc31_lem34 d k f hf hloop hk S c hc h hh T hT
    obtain ⟨out, hout⟩ := pc31_step6 f hp hloop S h hh T.length c T a j rfl hc hT hpair
    cases out with
    | next c' T' => exact ⟨c', T', a, j, hpair, hout⟩
    | done c' =>
      exact absurd ⟨c', (pc312_step6 f hp hloop S h hh c T a j _ hout hc hT hpair).2 c' rfl⟩ hno
  let st : ℕ → (Fin k → Finset (Fin n)) × List (Layer n k) := fun i =>
    Nat.rec (col, []) (fun _ p =>
      if hx : ∃ c' T', Iter f h p.1 p.2 (.next c' T') then (hx.choose, hx.choose_spec.choose)
      else p) i
  have hsucc : ∀ i, IsValidColoring f S (st i).1 → IsValidSeq f h (st i).1 (st i).2 →
      Iter f h (st i).1 (st i).2 (.next (st (i + 1)).1 (st (i + 1)).2) := by
    intro i hc hT
    have hx := hnext _ _ hc hT
    have e : st (i + 1) = (hx.choose, hx.choose_spec.choose) := by
      show (if hx : ∃ c' T', Iter f h (st i).1 (st i).2 (.next c' T') then
        (hx.choose, hx.choose_spec.choose) else st i) = _
      rw [dif_pos hx]
    rw [e]
    exact hx.choose_spec.choose_spec
  have hinv : ∀ i, IsValidColoring f S (st i).1 ∧ IsValidSeq f h (st i).1 (st i).2 := by
    intro i
    induction i with
    | zero => exact ⟨hcol, fun t ht => absurd ht (by simp [st])⟩
    | succ i ih =>
      obtain ⟨a, j, hpair, hs⟩ := hsucc i ih.1 ih.2
      exact (pc312_step6 f hp hloop S h hh _ _ a j _ hs ih.1 ih.2 hpair).1 _ _ rfl
  have := pc31_lem313 f hp hloop S col hcol h hh (2 ^ n) (fun i => (st i).1) (fun i => (st i).2)
    ⟨rfl, rfl⟩ (fun i _ => hsucc i (hinv i).1 (hinv i).2)
  exact lt_irrefl _ this

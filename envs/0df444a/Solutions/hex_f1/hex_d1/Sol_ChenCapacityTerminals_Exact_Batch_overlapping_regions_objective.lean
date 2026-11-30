-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.overlapping_regions_objective
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:39:57.70542+00:00
-- url     : https://prove2.me/submissions/691400dd-9bd4-42ea-bfeb-534db01d73d8

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

lemma or_list_sum {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma or_bridge {n : ℕ} (cap : Fin n → Fin n → ℝ) (X : Finset (Fin n)) :
    cut ⟨(univ : Finset (Fin n)).image Fin.val, (univ : Finset (Fin n)).toList.flatMap fun u =>
        (univ : Finset (Fin n)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩ (X.image Fin.val) =
      ∑ v ∈ X, ∑ u ∈ univ \ X, cap u v := by
  unfold cut weight
  rw [or_list_sum]
  simp only [List.map_map, Function.comp_def]
  rw [Finset.sum_map_toList]
  have hmem : ∀ u : Fin n, u.val ∈ X.image Fin.val ↔ u ∈ X := fun u => by
    simp only [mem_image]
    exact ⟨fun ⟨w, hw, hwe⟩ => (Fin.ext hwe) ▸ hw, fun h => ⟨u, h, rfl⟩⟩
  have hin : ∀ u : Fin n, u.val ∈ (univ : Finset (Fin n)).image Fin.val \ X.image Fin.val ↔ u ∉ X :=
    fun u => by
      rw [mem_sdiff, hmem]
      exact ⟨fun h => h.2, fun h => ⟨mem_image_of_mem _ (mem_univ u), h⟩⟩
  simp only [Finset.sum_map_toList, hin, hmem]
  rw [Finset.sum_comm]
  have hy : ∀ y, (∑ x, if x ∉ X ∧ y ∈ X then cap x y else 0) =
      if y ∈ X then ∑ x ∈ univ \ X, cap x y else 0 := by
    intro y
    split_ifs with hyX
    · rw [← Finset.sum_filter]; congr 1; ext x; simp [hyX]
    · simp [hyX]
  simp_rw [hy]
  rw [← Finset.sum_filter]; congr 1; ext x; simp

set_option maxRecDepth 100000 in
lemma or_abstract :
    let cap : Fin 6 → Fin 6 → ℤ := fun u v =>
      if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0
    ∀ X : Finset (Fin 6), (0 : Fin 6) ∉ X →
      ((5 : Fin 6) ∉ X → (X.sum fun v => (Finset.univ \ X).sum fun u => cap u v) = 11 * X.card) ∧
      ((5 : Fin 6) ∈ X → (X.sum fun v => (Finset.univ \ X).sum fun u => cap u v) =
        1 + (X.erase 5).card) := by
  decide

theorem solution :
    -- the Figure 1 network: root q = 0, terminals 1, 2, 3, 4, nontarget x = 5
    let cap : Fin 6 → Fin 6 → ℝ := fun u v =>
      if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0
    let G : Network := ⟨(univ : Finset (Fin 6)).image Fin.val, (univ : Finset (Fin 6)).toList.flatMap fun u =>
      (univ : Finset (Fin 6)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩
    -- excluding x, every terminal of a rooted side pays 1 + 10 = 11 ...
    (∀ Y, RootSide G 0 Y → 5 ∉ Y → cut G Y = 11 * Y.card) ∧
    -- ... including x, the side pays one for x and one for each terminal it contains ...
    (∀ Y, RootSide G 0 Y → 5 ∈ Y → cut G Y = 1 + (Y.erase 5).card) ∧
    -- ... so for any terminal group J and U = 5, excluding x gives objective at least zero,
    -- while including x each selected terminal costs one and earns five
    (∀ J ⊆ ({1, 2, 3, 4} : Finset ℕ), ∀ Y, RootSide G 0 Y →
      (5 ∉ Y → 0 ≤ cut G Y - 5 * ((J ∩ Y).card : ℝ)) ∧
      (5 ∈ Y → cut G Y - 5 * ((J ∩ Y).card : ℝ) =
        1 + (((Y.erase 5) \ J).card : ℝ) - 4 * ((J ∩ Y).card : ℝ))) := by
  intro cap G
  have hbr := or_bridge cap
  have hab := or_abstract
  dsimp only at hab
  have hcast : ∀ X : Finset (Fin 6),
      (Int.cast (X.sum fun v => (univ \ X).sum fun u =>
        (if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0 : ℤ)) : ℝ) =
        ∑ v ∈ X, ∑ u ∈ univ \ X, cap u v := by
    intro X; push_cast; rfl
  -- transfer to preimages
  have key : ∀ Y, RootSide G 0 Y →
      (5 ∉ Y → cut G Y = 11 * Y.card) ∧ (5 ∈ Y → cut G Y = 1 + (Y.erase 5).card) := by
    intro Y hY
    obtain ⟨hYV, -, hY0⟩ := hY
    set X' := univ.filter fun v : Fin 6 => v.val ∈ Y
    have hYe : Y = X'.image Fin.val := by
      ext n
      simp only [X', mem_image, mem_filter, mem_univ, true_and]
      constructor
      · intro hn
        obtain ⟨v, -, hv⟩ := mem_image.1 (hYV hn)
        exact ⟨v, hv ▸ hn, hv⟩
      · rintro ⟨v, hv, rfl⟩; exact hv
    have hX'0 : (0 : Fin 6) ∉ X' := by simpa [X'] using hY0
    have h5 : (5 ∈ Y) ↔ ((5 : Fin 6) ∈ X') := by simp [X']
    have hcard : Y.card = X'.card := by rw [hYe, card_image_of_injective _ Fin.val_injective]
    have hcarde : (Y.erase 5).card = (X'.erase 5).card := by
      calc (Y.erase 5).card = ((X'.image Fin.val).erase (Fin.val (5 : Fin 6))).card := by rw [hYe]; rfl
        _ = ((X'.erase 5).image Fin.val).card := by rw [Finset.image_erase Fin.val_injective]
        _ = (X'.erase 5).card := card_image_of_injective _ Fin.val_injective
    have hcut : cut G Y = (Int.cast (X'.sum fun v => (univ \ X').sum fun u =>
        (if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0 : ℤ)) : ℝ) := by
      rw [hcast, ← hbr, ← hYe]
    obtain ⟨hn, hy⟩ := hab X' hX'0
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hcut, hn (fun h' => h (h5.2 h')), hcard]; push_cast; ring
    · rw [hcut, hy (h5.1 h), hcarde]; push_cast; ring
  refine ⟨fun Y hY => (key Y hY).1, fun Y hY => (key Y hY).2, fun J hJ Y hY => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [(key Y hY).1 h]
    have : ((J ∩ Y).card : ℝ) ≤ Y.card := by exact_mod_cast card_le_card inter_subset_right
    have h0 : (0 : ℝ) ≤ Y.card := Nat.cast_nonneg _
    linarith
  · rw [(key Y hY).2 h]
    -- Y.erase 5 splits into its selected and unselected terminals
    have hJ5 : (5 : ℕ) ∉ J := fun h5 => by have := hJ h5; simp at this
    have hsplit : (Y.erase 5).card = ((Y.erase 5) \ J).card + (J ∩ Y).card := by
      have h1 : J ∩ Y = (Y.erase 5) ∩ J := by
        ext a; simp only [mem_inter, mem_erase]
        constructor
        · rintro ⟨ha, hb⟩; exact ⟨⟨fun e => hJ5 (e ▸ ha), hb⟩, ha⟩
        · rintro ⟨⟨-, hb⟩, ha⟩; exact ⟨ha, hb⟩
      rw [h1, card_sdiff_add_card_inter]
    rw [hsplit]; push_cast; ring

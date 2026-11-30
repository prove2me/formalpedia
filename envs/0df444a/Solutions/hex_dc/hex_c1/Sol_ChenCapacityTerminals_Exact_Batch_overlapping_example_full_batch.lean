-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.overlapping_example_full_batch
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:10:39.32113+00:00
-- url     : https://prove2.me/submissions/790858ee-8a3e-4f79-8976-6d5fb25ab564

import Theorems.hex_79.hex_db.Thm_ChenCapacityTerminals_Exact_Batch_overlapping_regions_network
import Theorems.hex_20.hex_56.Thm_ChenCapacityTerminals_Exact_Batch_lemma_3_1_one_oracle_call
import Theorems.hex_0a.hex_63.Thm_ChenCapacityTerminals_Exact_redirect_restriction
import Theorems.hex_98.hex_c3.Thm_ChenCapacityTerminals_Exact_flowCutAnswer_optimal

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

lemma ob_list_sum {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma ob_bridge {n : ℕ} (cap : Fin n → Fin n → ℝ) (X : Finset (Fin n)) :
    cut ⟨(univ : Finset (Fin n)).image Fin.val, (univ : Finset (Fin n)).toList.flatMap fun u =>
        (univ : Finset (Fin n)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩ (X.image Fin.val) =
      ∑ v ∈ X, ∑ u ∈ univ \ X, cap u v := by
  unfold cut weight
  rw [ob_list_sum]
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

lemma ob_cut_empty (G : Network) : cut G ∅ = 0 := by
  unfold cut weight; simp

set_option maxRecDepth 100000 in
lemma ob_abstract :
    let cap : Fin 6 → Fin 6 → ℤ := fun u v =>
      if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0
    let f : Finset (Fin 6) → ℤ := fun X => X.sum fun v => (Finset.univ \ X).sum fun u => cap u v
    f {5, 1, 2, 3, 4} = 5 ∧
    ∀ X : Finset (Fin 6), (0 : Fin 6) ∉ X →
      f {5, 1, 2, 3, 4} - 5 * (({1, 2, 3, 4} : Finset (Fin 6)) ∩ {5, 1, 2, 3, 4}).card ≤
        f X - 5 * (({1, 2, 3, 4} : Finset (Fin 6)) ∩ X).card ∧
      (f X - 5 * (({1, 2, 3, 4} : Finset (Fin 6)) ∩ X).card =
        f {5, 1, 2, 3, 4} - 5 * (({1, 2, 3, 4} : Finset (Fin 6)) ∩ {5, 1, 2, 3, 4}).card →
          X = {5, 1, 2, 3, 4}) := by
  decide

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (z : ℕ) (hz : 6 ≤ z) :
    -- the Figure 1 network: root q = 0, terminals 1, 2, 3, 4, nontarget x = 5
    let cap : Fin 6 → Fin 6 → ℝ := fun u v =>
      if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0
    let G : Network := ⟨(univ : Finset (Fin 6)).image Fin.val, (univ : Finset (Fin 6)).toList.flatMap fun u =>
      (univ : Finset (Fin 6)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩
    -- one batch with all four terminals at threshold U = 5
    let J : Finset ℕ := {1, 2, 3, 4}
    let B : Finset ℕ := (O ⟨enclosureNetwork G J 5 z, 0, z⟩).shore.erase z
    -- the restriction to the region, with external tails redirected to the root
    let R : Network := ⟨insert 0 B, (G.arcs.filter (fun e => e.head ∈ B)).map
        (fun e => ⟨if e.tail ∈ B then e.tail else 0, e.head, e.capacity⟩)⟩
    -- the region is {x, 1, 2, 3, 4} ...
    B = {5, 1, 2, 3, 4} ∧
    -- ... and every leaf query q → t in the restriction reports the exact pair value 2 < U,
    -- with a shore that is a minimum q-to-t sink side of the original graph
    (∀ t ∈ J, cut R (O ⟨R, 0, t⟩).shore = 2 ∧ cut G (O ⟨R, 0, t⟩).shore = 2 ∧
      OptimalPair G 0 t (O ⟨R, 0, t⟩).shore) := by
  intro cap G J B R
  obtain ⟨hV, -, -, h4⟩ := ChenCapacityTerminals.Exact.Batch.overlapping_regions_network
  have hab := ob_abstract
  dsimp only at hab
  obtain ⟨hval5, habs⟩ := hab
  have hbr := ob_bridge cap
  have hcast : ∀ X : Finset (Fin 6),
      (Int.cast (X.sum fun v => (univ \ X).sum fun u =>
        (if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0 : ℤ)) : ℝ) =
        ∑ v ∈ X, ∑ u ∈ univ \ X, cap u v := by
    intro X; push_cast; rfl
  have himg : ∀ Y ⊆ G.vertices, Y = (univ.filter fun v : Fin 6 => v.val ∈ Y).image Fin.val := by
    intro Y hY
    ext n
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · intro hn
      obtain ⟨v, -, hv⟩ := mem_image.1 (hY hn)
      exact ⟨v, hv ▸ hn, hv⟩
    · rintro ⟨v, hv, rfl⟩; exact hv
  have hinter : ∀ (J X : Finset (Fin 6)),
      ((J.image Fin.val) ∩ (X.image Fin.val)).card = (J ∩ X).card := by
    intro J X
    rw [← Finset.image_inter_of_injOn _ _ (Fin.val_injective.injOn)]
    exact card_image_of_injective _ Fin.val_injective
  have eR : ({5, 1, 2, 3, 4} : Finset ℕ) = ({5, 1, 2, 3, 4} : Finset (Fin 6)).image Fin.val := by decide
  have eJ : J = ({1, 2, 3, 4} : Finset (Fin 6)).image Fin.val := by decide
  have h0 : (0 : ℕ) ∈ G.vertices := mem_image.2 ⟨0, mem_univ _, rfl⟩
  have hzV : z ∉ G.vertices := by
    intro h
    obtain ⟨v, -, hv⟩ := mem_image.1 h
    have := v.isLt; omega
  have hJsub : J ⊆ G.vertices \ {0} := by
    intro t ht
    simp only [J, mem_insert, mem_singleton] at ht
    rw [mem_sdiff, mem_singleton]
    exact ⟨mem_image.2 ⟨⟨t, by omega⟩, mem_univ _, rfl⟩, by omega⟩
  obtain ⟨-, hEnc, -⟩ := ChenCapacityTerminals.Exact.Batch.lemma_3_1_one_oracle_call O hO G hV 0 h0
    J hJsub 5 (by norm_num) z hzV (fun _ => 0)
  -- objective of the region: 5 - 20 = -15
  have hobjR : cut G {5, 1, 2, 3, 4} - 5 * ((J ∩ {5, 1, 2, 3, 4}).card : ℝ) = -15 := by
    rw [eR, hbr, ← hcast, hval5, eJ, hinter,
      show (({1, 2, 3, 4} : Finset (Fin 6)) ∩ {5, 1, 2, 3, 4}).card = 4 by decide]
    norm_num
  have hRsub : ({5, 1, 2, 3, 4} : Finset ℕ) ⊆ G.vertices \ {0} := by
    intro t ht; simp only [mem_insert, mem_singleton] at ht
    rw [mem_sdiff, mem_singleton]; exact ⟨mem_image.2 ⟨⟨t, by omega⟩, mem_univ _, rfl⟩, by omega⟩
  have hle : cut G B - 5 * ((J ∩ B).card : ℝ) ≤ -15 := by
    have := hEnc.2 _ hRsub
    unfold enclosureObjective at this
    rw [hobjR] at this
    exact this
  have hBne : B.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hB
    rw [hB] at hle
    simp only [inter_empty, card_empty, Nat.cast_zero, mul_zero, sub_zero, ob_cut_empty] at hle
    linarith
  have hBV : B ⊆ G.vertices := fun x hx => (mem_sdiff.1 (hEnc.1 hx)).1
  have hB0 : (0 : ℕ) ∉ B := fun h => by have := hEnc.1 h; simp at this
  -- identify B with the region via the abstract uniqueness
  have hBR : B = {5, 1, 2, 3, 4} := by
    set X' := univ.filter fun v : Fin 6 => v.val ∈ B
    have hBe : B = X'.image Fin.val := himg B hBV
    have hX'0 : (0 : Fin 6) ∉ X' := by simpa [X'] using hB0
    obtain ⟨hge, heq⟩ := habs X' hX'0
    have hobjB : cut G B - 5 * ((J ∩ B).card : ℝ) =
        (Int.cast ((X'.sum fun v => (univ \ X').sum fun u =>
          (if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0 : ℤ)) -
          5 * (({1, 2, 3, 4} : Finset (Fin 6)) ∩ X').card) : ℝ) := by
      rw [hBe, hbr, eJ, hinter, ← hcast]; push_cast; ring
    have hge' : (-15 : ℝ) ≤ cut G B - 5 * ((J ∩ B).card : ℝ) := by
      rw [hobjB]
      have := Int.cast_le (R := ℝ) |>.mpr hge
      rw [hval5] at this
      have hc : (({1, 2, 3, 4} : Finset (Fin 6)) ∩ {5, 1, 2, 3, 4}).card = 4 := by decide
      rw [hc] at this
      push_cast at this ⊢
      linarith
    have hEq : cut G B - 5 * ((J ∩ B).card : ℝ) = -15 := le_antisymm hle hge'
    have hX' : X' = {5, 1, 2, 3, 4} := by
      apply heq
      have hc : (({1, 2, 3, 4} : Finset (Fin 6)) ∩ {5, 1, 2, 3, 4}).card = 4 := by decide
      rw [hval5, hc]
      have : ((((X'.sum fun v => (univ \ X').sum fun u =>
          (if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0 : ℤ)) -
          5 * (({1, 2, 3, 4} : Finset (Fin 6)) ∩ X').card) : ℤ) : ℝ) = ((5 - 5 * 4 : ℤ) : ℝ) := by
        rw [← hobjB, hEq]; norm_num
      exact_mod_cast this
    rw [hBe, hX']; decide
  refine ⟨hBR, fun t ht => ?_⟩
  -- leaves: the restriction to B preserves the cuts of subsets of B
  obtain ⟨hres, -, -⟩ := ChenCapacityTerminals.Exact.redirect_restriction G 0 B (fun _ => 0) hV hB0
  have hres' : ∀ X ⊆ B, cut R X = cut G X := hres
  have ht' : 1 ≤ t ∧ t ≤ 4 := by simp only [J, mem_insert, mem_singleton] at ht; omega
  obtain ⟨hGopt, hG2⟩ := h4 t (by simp only [mem_insert, mem_singleton]; omega)
  have htB : t ∈ B := by rw [hBR]; simp only [mem_insert, mem_singleton]; omega
  have hpairB : ({t, 5} : Finset ℕ) ⊆ B := by
    rw [hBR]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; omega
  have hRV : R.Valid := by
    intro a ha
    simp only [R, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
    obtain ⟨a', ⟨ha'G, ha'C⟩, rfl⟩ := ha
    refine ⟨?_, mem_insert_of_mem ha'C, (hV a' ha'G).2.2⟩
    split_ifs with h
    · exact mem_insert_of_mem h
    · exact mem_insert_self _ _
  have ht0 : (0 : ℕ) ≠ t := by omega
  have hQ : (⟨R, 0, t⟩ : ExactQuery).Valid := ⟨hRV, mem_insert_self _ _, mem_insert_of_mem htB, ht0⟩
  have hopt : OptimalPair R 0 t (O ⟨R, 0, t⟩).shore := flowCutAnswer_optimal R 0 t _ _ (hO _ hQ).2
  obtain ⟨⟨⟨hXV, hXne, hX0⟩, hXt⟩, hXmin⟩ := hopt
  have hXB : (O ⟨R, 0, t⟩).shore ⊆ B := by
    intro x hx
    rcases mem_insert.1 (hXV hx) with h | h
    · exact absurd (h ▸ hx) hX0
    · exact h
  have hpairR : PairSide R 0 t {t, 5} :=
    ⟨⟨fun x hx => mem_insert_of_mem (hpairB hx), insert_nonempty _ _, by
      simp only [mem_insert, mem_singleton]; omega⟩, mem_insert_self _ _⟩
  have hcutR : cut R (O ⟨R, 0, t⟩).shore ≤ 2 := by
    have := hXmin _ hpairR
    rw [hres' _ hpairB, hG2] at this
    exact this
  have hcutG : cut G (O ⟨R, 0, t⟩).shore = cut R (O ⟨R, 0, t⟩).shore := (hres' _ hXB).symm
  have hsideG : PairSide G 0 t (O ⟨R, 0, t⟩).shore :=
    ⟨⟨fun x hx => hBV (hXB hx), hXne, hX0⟩, hXt⟩
  have hlow : 2 ≤ cut G (O ⟨R, 0, t⟩).shore := by
    rw [← hG2]; exact hGopt.2 _ hsideG
  have hval : cut G (O ⟨R, 0, t⟩).shore = 2 := le_antisymm (hcutG ▸ hcutR) hlow
  refine ⟨by rw [← hcutG, hval], hval, hsideG, fun Y hY => ?_⟩
  rw [hval, ← hG2]
  exact hGopt.2 Y hY

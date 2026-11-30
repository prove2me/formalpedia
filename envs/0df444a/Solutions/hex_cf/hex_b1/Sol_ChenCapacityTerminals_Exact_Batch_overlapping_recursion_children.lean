-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.overlapping_recursion_children
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:09:23.059211+00:00
-- url     : https://prove2.me/submissions/7eb79709-fd16-468d-8ff4-519f32675365

import Theorems.hex_dc.hex_c1.Thm_ChenCapacityTerminals_Exact_Batch_overlapping_example_full_batch
import Theorems.hex_79.hex_db.Thm_ChenCapacityTerminals_Exact_Batch_overlapping_regions_network
import Theorems.hex_20.hex_56.Thm_ChenCapacityTerminals_Exact_Batch_lemma_3_1_one_oracle_call
import Theorems.hex_0a.hex_63.Thm_ChenCapacityTerminals_Exact_redirect_restriction

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

lemma rc_list_sum {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma rc_bridge {n : ℕ} (cap : Fin n → Fin n → ℝ) (X : Finset (Fin n)) :
    cut ⟨(univ : Finset (Fin n)).image Fin.val, (univ : Finset (Fin n)).toList.flatMap fun u =>
        (univ : Finset (Fin n)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩ (X.image Fin.val) =
      ∑ v ∈ X, ∑ u ∈ univ \ X, cap u v := by
  unfold cut weight
  rw [rc_list_sum]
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

lemma rc_cut_empty (G : Network) : cut G ∅ = 0 := by
  unfold cut weight; simp

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (z : ℕ) (hz : 6 ≤ z) :
    -- the Figure 1 network: root q = 0, terminals 1, 2, 3, 4, nontarget x = 5
    let cap : Fin 6 → Fin 6 → ℝ := fun u v =>
      if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0
    let G : Network := ⟨(univ : Finset (Fin 6)).image Fin.val, (univ : Finset (Fin 6)).toList.flatMap fun u =>
      (univ : Finset (Fin 6)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩
    -- top level: one group J = {1, 2, 3, 4} at U = 5, with region B
    let B : Finset ℕ := (O ⟨enclosureNetwork G {1, 2, 3, 4} 5 z, 0, z⟩).shore.erase z
    -- the restriction to B, external tails redirected to the root
    let R : Network := ⟨insert 0 B, (G.arcs.filter (fun e => e.head ∈ B)).map
        (fun e => ⟨if e.tail ∈ B then e.tail else 0, e.head, e.capacity⟩)⟩
    -- split the group in half and recurse in the restriction: both child regions retain x
    B = {5, 1, 2, 3, 4} ∧
    (O ⟨enclosureNetwork R {1, 2} 5 z, 0, z⟩).shore.erase z = {5, 1, 2} ∧
    (O ⟨enclosureNetwork R {3, 4} 5 z, 0, z⟩).shore.erase z = {5, 3, 4} := by
  intro cap G B R
  obtain ⟨hV, hJ1, hJ2, -⟩ := ChenCapacityTerminals.Exact.Batch.overlapping_regions_network
  obtain ⟨hB, -⟩ := ChenCapacityTerminals.Exact.Batch.overlapping_example_full_batch O hO z hz
  have hB' : B = {5, 1, 2, 3, 4} := hB
  refine ⟨hB', ?_⟩
  have hB0 : (0 : ℕ) ∉ B := by rw [hB']; decide
  obtain ⟨hres, -, -⟩ := ChenCapacityTerminals.Exact.redirect_restriction G 0 B (fun _ => 0) hV hB0
  have hres' : ∀ X ⊆ B, cut R X = cut G X := hres
  have hBV : B ⊆ G.vertices := by rw [hB']; decide
  have hRV : R.Valid := by
    intro a ha
    simp only [R, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
    obtain ⟨a', ⟨ha'G, ha'C⟩, rfl⟩ := ha
    refine ⟨?_, mem_insert_of_mem ha'C, (hV a' ha'G).2.2⟩
    split_ifs with h
    · exact mem_insert_of_mem h
    · exact mem_insert_self _ _
  have hRverts : R.vertices \ {0} = B := by
    ext n; simp only [R, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h, hn⟩
      · exact absurd h hn
      · exact h
    · intro h; exact ⟨Or.inr h, fun h0 => hB0 (h0 ▸ h)⟩
  have hzR : z ∉ R.vertices := by
    intro h
    rcases mem_insert.1 h with h | h
    · omega
    · rw [hB'] at h; simp only [mem_insert, mem_singleton] at h; omega
  have hbr := rc_bridge cap
  have hcut3 : ∀ (R0 : Finset (Fin 6)) (c : Finset (Fin 6)), univ \ R0 = c →
      ∑ v ∈ R0, ∑ u ∈ univ \ R0, cap u v = ∑ v ∈ R0, ∑ u ∈ c, cap u v := by
    intro R0 c h; rw [h]
  have hc512 : cut G {5, 1, 2} = 3 := by
    have : ({5, 1, 2} : Finset ℕ) = ({5, 1, 2} : Finset (Fin 6)).image Fin.val := by decide
    rw [this, hbr, show (univ \ ({5, 1, 2} : Finset (Fin 6))) = {0, 3, 4} by decide]
    simp only [Finset.sum_insert (show (5:Fin 6) ∉ ({1, 2} : Finset (Fin 6)) by decide),
      Finset.sum_insert (show (1:Fin 6) ∉ ({2} : Finset (Fin 6)) by decide),
      Finset.sum_insert (show (0:Fin 6) ∉ ({3, 4} : Finset (Fin 6)) by decide),
      Finset.sum_insert (show (3:Fin 6) ∉ ({4} : Finset (Fin 6)) by decide), Finset.sum_singleton]
    simp only [cap]
    simp (config := {decide := true})
    norm_num
  have hc534 : cut G {5, 3, 4} = 3 := by
    have : ({5, 3, 4} : Finset ℕ) = ({5, 3, 4} : Finset (Fin 6)).image Fin.val := by decide
    rw [this, hbr, show (univ \ ({5, 3, 4} : Finset (Fin 6))) = {0, 1, 2} by decide]
    simp only [Finset.sum_insert (show (5:Fin 6) ∉ ({3, 4} : Finset (Fin 6)) by decide),
      Finset.sum_insert (show (3:Fin 6) ∉ ({4} : Finset (Fin 6)) by decide),
      Finset.sum_insert (show (0:Fin 6) ∉ ({1, 2} : Finset (Fin 6)) by decide),
      Finset.sum_insert (show (1:Fin 6) ∉ ({2} : Finset (Fin 6)) by decide), Finset.sum_singleton]
    simp only [cap]
    simp (config := {decide := true})
    norm_num
  -- child region in the restriction
  have child : ∀ (J Rg : Finset ℕ), J ⊆ B → Rg ⊆ B →
      cut G Rg - 5 * ((J ∩ Rg).card : ℝ) < 0 →
      (∀ X, RootSide G 0 X →
        cut G Rg - 5 * ((J ∩ Rg).card : ℝ) ≤ cut G X - 5 * ((J ∩ X).card : ℝ) ∧
        (cut G X - 5 * ((J ∩ X).card : ℝ) = cut G Rg - 5 * ((J ∩ Rg).card : ℝ) → X = Rg)) →
      (O ⟨enclosureNetwork R J 5 z, 0, z⟩).shore.erase z = Rg := by
    intro J Rg hJ hRg hneg huniq
    obtain ⟨-, hEnc, -⟩ := ChenCapacityTerminals.Exact.Batch.lemma_3_1_one_oracle_call O hO R hRV 0
      (mem_insert_self _ _) J (by rw [hRverts]; exact hJ) 5 (by norm_num) z hzR (fun _ => 0)
    set B1 := (O ⟨enclosureNetwork R J 5 z, 0, z⟩).shore.erase z with hB1def
    have hB1B : B1 ⊆ B := by rw [← hRverts]; exact hEnc.1
    have hle : cut G B1 - 5 * ((J ∩ B1).card : ℝ) ≤ cut G Rg - 5 * ((J ∩ Rg).card : ℝ) := by
      have := hEnc.2 Rg (by rw [hRverts]; exact hRg)
      unfold enclosureObjective at this
      rw [hres' _ hB1B, hres' _ hRg] at this
      exact this
    have hB1ne : B1.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      rw [he] at hle
      simp only [inter_empty, card_empty, Nat.cast_zero, mul_zero, sub_zero, rc_cut_empty] at hle
      linarith
    have hroot : RootSide G 0 B1 := ⟨hB1B.trans hBV, hB1ne, fun h => hB0 (hB1B h)⟩
    obtain ⟨hge, heq⟩ := huniq B1 hroot
    exact heq (le_antisymm hle hge)
  have h12B : ({1, 2} : Finset ℕ) ⊆ B := by rw [hB']; decide
  have h34B : ({3, 4} : Finset ℕ) ⊆ B := by rw [hB']; decide
  have h512B : ({5, 1, 2} : Finset ℕ) ⊆ B := by rw [hB']; decide
  have h534B : ({5, 3, 4} : Finset ℕ) ⊆ B := by rw [hB']; decide
  refine ⟨child {1, 2} {5, 1, 2} h12B h512B ?_ hJ1, child {3, 4} {5, 3, 4} h34B h534B ?_ hJ2⟩
  · rw [hc512, show (({1, 2} : Finset ℕ) ∩ {5, 1, 2}) = {1, 2} by decide]; norm_num
  · rw [hc534, show (({3, 4} : Finset ℕ) ∩ {5, 3, 4}) = {3, 4} by decide]; norm_num

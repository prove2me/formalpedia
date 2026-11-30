-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Trace.missed_optimum_network
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:26:59.331114+00:00
-- url     : https://prove2.me/submissions/99695529-234f-4658-a6d4-59c47a270dfc

import Theorems.hex_d0.hex_d8.Thm_ChenCapacityTerminals_Exact_Trace_missed_optimum_example
import Theorems.hex_6e.hex_3b.Thm_ChenCapacityTerminals_Exact_Trace_h_pair_value
import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

lemma tn_list_sum {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- the cut of an image set in the matrix network equals the entering capacity -/
lemma tn_bridge {T : Type} [Fintype T] [DecidableEq T] (e : T → ℕ) (he : Function.Injective e)
    (cap : T → T → ℕ) (X : Finset T) :
    cut ⟨univ.image e, (univ : Finset T).toList.flatMap fun u =>
        (univ : Finset T).toList.map fun v => (⟨e u, e v, (cap u v : ℝ)⟩ : Arc)⟩ (X.image e) =
      ((∑ v ∈ X, ∑ u ∈ Xᶜ, cap u v : ℕ) : ℝ) := by
  unfold cut weight
  rw [tn_list_sum]
  simp only [List.map_map, Function.comp_def]
  rw [Finset.sum_map_toList]
  have hmem : ∀ u, e u ∈ X.image e ↔ u ∈ X := fun u => by
    simp only [mem_image]
    exact ⟨fun ⟨w, hw, hwe⟩ => he hwe ▸ hw, fun h => ⟨u, h, rfl⟩⟩
  have hin : ∀ u, e u ∈ univ.image e \ X.image e ↔ u ∉ X := fun u => by
    rw [mem_sdiff, hmem]; simp
  simp only [Finset.sum_map_toList, hin, hmem]
  push_cast
  rw [Finset.sum_comm]
  have hy : ∀ y, (∑ x, if x ∉ X ∧ y ∈ X then ((cap x y : ℕ) : ℝ) else 0) =
      if y ∈ X then ∑ x ∈ Xᶜ, ((cap x y : ℕ) : ℝ) else 0 := by
    intro y
    split_ifs with hyX
    · rw [← Finset.sum_filter]; congr 1; ext x; simp [hyX]
    · simp [hyX]
  simp_rw [hy]
  rw [← Finset.sum_filter]; congr 1; ext x; simp

theorem solution (P : ℕ) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    -- one arc record for every ordered pair of vertices, with the capacities of the example
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    G.Valid ∧
    -- every whole pair {a_i, b_i} is an optimal rooted sink side of value 17 ...
    (∀ i : Fin P, OptimalRoot G 0 {2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} ∧
      cut G {2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} = 17) ∧
    -- ... each singleton {a_i} gives the initial upper bound 118 ...
    (∀ i : Fin P, cut G {2 + 2 * (i : ℕ)} = 118) ∧
    -- ... and {h} is a minimum r-to-h sink side, of value 87 + 2P (343 for P = 128)
    OptimalPair G 0 1 {1} ∧ cut G {1} = 87 + 2 * P := by
  intro e G
  have he : Function.Injective e := by
    intro x y hxy
    rcases x with x | ⟨i, x⟩ <;> rcases y with y | ⟨j, y⟩ <;>
      simp only [e, Sum.elim_inl, Sum.elim_inr] at hxy
    · cases x <;> cases y <;> simp_all
    · cases x <;> split_ifs at hxy <;> omega
    · cases y <;> split_ifs at hxy <;> omega
    · have : (i : ℕ) = j ∧ x = y := by
        cases x <;> cases y <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxy <;>
          first | exact ⟨by omega, rfl⟩ | (exfalso; omega)
      rw [Fin.ext this.1, this.2]
  have hbr := tn_bridge e he Trace.cap
  -- every subset of the vertex set is an image
  have himg : ∀ Y ⊆ G.vertices, Y = (univ.filter fun v => e v ∈ Y).image e := by
    intro Y hY
    ext n
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · intro hn
      obtain ⟨v, -, hv⟩ := mem_image.1 (hY hn)
      exact ⟨v, hv ▸ hn, hv⟩
    · rintro ⟨v, hv, rfl⟩; exact hv
  have hmemimg : ∀ (X : Finset (Trace.TV P)) v, e v ∈ X.image e ↔ v ∈ X := fun X v => by
    simp only [mem_image]
    exact ⟨fun ⟨w, hw, hwe⟩ => he hwe ▸ hw, fun h => ⟨v, h, rfl⟩⟩
  have hsub : ∀ X : Finset (Trace.TV P), X.image e ⊆ G.vertices :=
    fun X => image_subset_image (subset_univ X)
  have hpairimg : ∀ i : Fin P, ({2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} : Finset ℕ) =
      ({.inr (i, true), .inr (i, false)} : Finset (Trace.TV P)).image e := by
    intro i; simp [e, Finset.image_insert]; ring_nf
  have hsingimg : ∀ i : Fin P, ({2 + 2 * (i : ℕ)} : Finset ℕ) =
      ({.inr (i, true)} : Finset (Trace.TV P)).image e := by
    intro i; simp [e]
  have hhimg : ({1} : Finset ℕ) = ({.inl true} : Finset (Trace.TV P)).image e := by simp [e]
  have hrv : (0 : ℕ) = e (.inl false) := by simp [e]
  obtain ⟨hpair, -, hsing, -, -, -, hlow⟩ := ChenCapacityTerminals.Exact.Trace.missed_optimum_example P
  obtain ⟨hhlow, hhval⟩ := ChenCapacityTerminals.Exact.Trace.h_pair_value P
  simp only [Trace.enter] at hpair hsing hlow hhlow hhval
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [G, List.mem_flatMap, List.mem_map, Finset.mem_toList, mem_univ, true_and] at ha
    obtain ⟨u, v, rfl⟩ := ha
    exact ⟨mem_image_of_mem e (mem_univ u), mem_image_of_mem e (mem_univ v), Nat.cast_nonneg _⟩
  · intro i
    have hval : cut G {2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} = 17 := by
      rw [hpairimg i, hbr, hpair i]; norm_num
    refine ⟨⟨⟨?_, ?_, ?_⟩, fun Y hY => ?_⟩, hval⟩
    · rw [hpairimg i]; exact hsub _
    · exact insert_nonempty _ _
    · simp only [mem_insert, mem_singleton]; omega
    · rw [hval]
      obtain ⟨hYV, hYne, hYr⟩ := hY
      rw [himg Y hYV, hbr]
      have h1 : Sum.inl false ∉ (univ.filter fun v => e v ∈ Y) := by
        simp only [mem_filter, mem_univ, true_and]; rw [← hrv]; exact hYr
      have h2 : (univ.filter fun v => e v ∈ Y).Nonempty := by
        obtain ⟨n, hn⟩ := hYne
        rw [himg Y hYV] at hn
        obtain ⟨v, hv, -⟩ := mem_image.1 hn
        exact ⟨v, hv⟩
      exact_mod_cast hlow _ h1 h2
  · intro i
    rw [hsingimg i, hbr, hsing i]; norm_num
  · refine ⟨⟨⟨?_, singleton_nonempty _, by simp⟩, mem_singleton_self _⟩, fun Y hY => ?_⟩
    · rw [hhimg]; exact hsub _
    · obtain ⟨⟨hYV, -, hYr⟩, hYh⟩ := hY
      rw [hhimg, hbr, hhval, himg Y hYV, hbr]
      have h1 : Sum.inl false ∉ (univ.filter fun v => e v ∈ Y) := by
        simp only [mem_filter, mem_univ, true_and]; rw [← hrv]; exact hYr
      have h2 : Sum.inl true ∈ (univ.filter fun v => e v ∈ Y) := by
        simp only [mem_filter, mem_univ, true_and]; simpa [e] using hYh
      exact_mod_cast hhlow _ h1 h2
  · rw [hhimg, hbr, hhval]; push_cast; ring

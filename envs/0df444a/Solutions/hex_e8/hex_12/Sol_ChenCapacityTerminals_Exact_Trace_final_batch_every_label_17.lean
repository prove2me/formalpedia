-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Trace.final_batch_every_label_17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:32:04.343713+00:00
-- url     : https://prove2.me/submissions/bc1575de-17f0-45d7-82b7-2f95ff5fd0f8

import Theorems.hex_d0.hex_d8.Thm_ChenCapacityTerminals_Exact_Trace_missed_optimum_example
import Theorems.hex_20.hex_56.Thm_ChenCapacityTerminals_Exact_Batch_lemma_3_1_one_oracle_call
import Theorems.hex_01.hex_c5.Thm_ChenCapacityTerminals_Exact_Trace_final_batch_group_regions
import Theorems.hex_0a.hex_63.Thm_ChenCapacityTerminals_Exact_redirect_restriction
import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

lemma fb_list_sum {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- the cut of an image set in the matrix network equals the entering capacity -/
lemma fb_bridge {T : Type} [Fintype T] [DecidableEq T] (e : T → ℕ) (he : Function.Injective e)
    (cap : T → T → ℕ) (X : Finset T) :
    cut ⟨univ.image e, (univ : Finset T).toList.flatMap fun u =>
        (univ : Finset T).toList.map fun v => (⟨e u, e v, (cap u v : ℝ)⟩ : Arc)⟩ (X.image e) =
      ((∑ v ∈ X, ∑ u ∈ Xᶜ, cap u v : ℕ) : ℝ) := by
  unfold cut weight
  rw [fb_list_sum]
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

section
open ChenCapacityTerminals.Exact.Trace

/-- pointwise: a pair vertex in X receives at least its root arc plus 101 if its partner is outside -/
lemma fb_point {P : ℕ} (X : Finset (Trace.TV P)) (i : Fin P) (x : Bool) (hX : Sum.inl false ∉ X) :
    (cap (Sum.inl false) (Sum.inr (i, x)) : ℤ) + (if Sum.inr (i, !x) ∈ X then 0 else 101) ≤
      ∑ u ∈ Xᶜ, (cap u (Sum.inr (i, x)) : ℤ) := by
  have hr : Sum.inl false ∈ Xᶜ := mem_compl.2 hX
  by_cases hp : (Sum.inr (i, !x) : TV P) ∈ X
  · rw [if_pos hp, add_zero]
    exact single_le_sum (f := fun u => (cap u (Sum.inr (i, x)) : ℤ)) (fun _ _ => Nat.cast_nonneg _) hr
  · rw [if_neg hp]
    have hp' : (Sum.inr (i, !x) : TV P) ∈ Xᶜ := mem_compl.2 hp
    have hne : (Sum.inl false : TV P) ≠ Sum.inr (i, !x) := by simp
    have := sum_le_sum_of_subset_of_nonneg (f := fun u => (cap u (Sum.inr (i, x)) : ℤ))
      (show ({Sum.inl false, Sum.inr (i, !x)} : Finset (TV P)) ⊆ Xᶜ by
        intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
      (fun _ _ _ => Nat.cast_nonneg _)
    rw [sum_pair hne] at this
    have hc : (cap (Sum.inr (i, !x)) (Sum.inr (i, x)) : ℤ) = 101 := by
      rw [cap_pair]; cases x <;> simp
    linarith

end

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ)
    (z : ℕ) (hz : 2 * P + 2 ≤ z) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i (so both labels of pair i have n / 2 = i + 1)
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- pin h: identify {r, h} to the root; C is the set of remaining labels
    let C : Finset ℕ := G.vertices \ {0, 1}
    let R : Network := ⟨insert 0 C, (G.arcs.filter (fun a => a.head ∈ C)).map
        (fun a => ⟨if a.tail ∈ C then a.tail else 0, a.head, a.capacity⟩)⟩
    -- every one of the 2P labels, a or b: its leaf call at U = 32 returns its pair, which is a
    -- minimum q-to-n sink side of the pinned graph of value 17 < U
    ∀ n ∈ C, (O ⟨enclosureNetwork R {n} 32 z, 0, z⟩).shore.erase z = C.filter (fun m => m / 2 = n / 2) ∧
      OptimalPair R 0 n (C.filter fun m => m / 2 = n / 2) ∧ cut R (C.filter fun m => m / 2 = n / 2) = 17 := by
  intro e G C R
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
  have hbr := fb_bridge e he Trace.cap
  have hV : G.Valid := by
    intro a ha
    simp only [G, List.mem_flatMap, List.mem_map, Finset.mem_toList, mem_univ, true_and] at ha
    obtain ⟨u, v, rfl⟩ := ha
    exact ⟨mem_image_of_mem e (mem_univ u), mem_image_of_mem e (mem_univ v), Nat.cast_nonneg _⟩
  let Pv : Finset (Trace.TV P) := (univ : Finset (Fin P × Bool)).image Sum.inr
  have he0 : ∀ v, e v = 0 ↔ v = Sum.inl false := by
    intro v; rcases v with b | ⟨i, x⟩
    · cases b <;> simp [e]
    · cases x <;> simp [e]
  have he1 : ∀ v, e v = 1 ↔ v = Sum.inl true := by
    intro v; rcases v with b | ⟨i, x⟩
    · cases b <;> simp [e]
    · cases x <;> simp [e] <;> omega
  have hCimg : C = Pv.image e := by
    ext n
    simp only [C, G, mem_sdiff, mem_image, mem_univ, true_and, mem_insert, mem_singleton, Pv]
    constructor
    · rintro ⟨⟨v, rfl⟩, hn⟩
      rcases v with b | p
      · exfalso; cases b
        · exact hn (Or.inl (by simp [e]))
        · exact hn (Or.inr (by simp [e]))
      · exact ⟨Sum.inr p, ⟨p, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨p, rfl⟩, rfl⟩
      refine ⟨⟨_, rfl⟩, ?_⟩
      rintro (h | h)
      · exact absurd ((he0 _).1 h) (by simp)
      · exact absurd ((he1 _).1 h) (by simp)
  have h0C : (0 : ℕ) ∉ C := by simp [C]
  obtain ⟨hres, -, -⟩ := ChenCapacityTerminals.Exact.redirect_restriction G 0 C (fun _ => 0) hV h0C
  have hres' : ∀ X ⊆ C, cut R X = cut G X := hres
  have hRV : R.Valid := by
    intro a ha
    simp only [R, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
    obtain ⟨a', ⟨ha'G, ha'C⟩, rfl⟩ := ha
    refine ⟨?_, mem_insert_of_mem ha'C, (hV a' ha'G).2.2⟩
    split_ifs with h
    · exact mem_insert_of_mem h
    · exact mem_insert_self _ _
  have hRverts : R.vertices \ {0} = C := by
    ext n; simp only [R, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h, hn⟩
      · exact absurd h hn
      · exact h
    · intro h; exact ⟨Or.inr h, fun h0 => h0C (h0 ▸ h)⟩
  have hzR : z ∉ R.vertices := by
    intro h
    rcases mem_insert.1 h with h | h
    · omega
    · have hv := (mem_sdiff.1 h).1
      obtain ⟨v, -, hv⟩ := mem_image.1 hv
      have : e v < 2 * P + 2 := by
        rcases v with b | ⟨i, x⟩
        · cases b <;> simp [e]
        · have := i.isLt; cases x <;> simp [e] <;> omega
      omega
  -- every subset of C is the image of its preimage among the pair vertices
  have hpre : ∀ X ⊆ C, X = (Pv.filter fun v => e v ∈ X).image e := by
    intro X hX
    ext n
    constructor
    · intro hn
      have := hX hn
      rw [hCimg] at this
      obtain ⟨v, hv, rfl⟩ := mem_image.1 this
      exact mem_image.2 ⟨v, mem_filter.2 ⟨hv, hn⟩, rfl⟩
    · intro hn
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hn
      exact (mem_filter.1 hv).2
  have hright : ∀ X : Finset ℕ, ∀ v ∈ Pv.filter fun v => e v ∈ X, v.isRight := by
    intro X v hv
    obtain ⟨p, -, rfl⟩ := mem_image.1 (mem_filter.1 hv).1
    rfl
  intro n hnC
  have hcutX : ∀ X ⊆ C, cut R X = ((Trace.enter (Pv.filter fun v => e v ∈ X) : ℕ) : ℝ) := by
    intro X hX
    rw [hres' X hX]
    conv_lhs => rw [hpre X hX]
    rw [hbr]; rfl
  obtain ⟨-, -, -, -, -, -, h17⟩ := ChenCapacityTerminals.Exact.Trace.missed_optimum_example P
  obtain ⟨-, hunion, -, -, -, -, -⟩ := ChenCapacityTerminals.Exact.Trace.missed_optimum_example P
  -- n is a label of some pair i
  have hn' := hnC
  rw [hCimg] at hn'
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hn'
  obtain ⟨⟨i, x⟩, -, rfl⟩ := mem_image.1 hv
  have hediv : ∀ (j : Fin P) (y : Bool), e (Sum.inr (j, y)) / 2 = (j : ℕ) + 1 := by
    intro j y; cases y <;> simp [e] <;> omega
  -- the region of the label
  have hreg := ChenCapacityTerminals.Exact.Trace.final_batch_group_regions O hO P z hz {e (Sum.inr (i, x))}
    (singleton_subset_iff.2 hnC)
  have hT : (C.filter fun m => ∃ m' ∈ ({e (Sum.inr (i, x))} : Finset ℕ), m / 2 = m' / 2) =
      C.filter (fun m => m / 2 = e (Sum.inr (i, x)) / 2) := by
    apply filter_congr; intro m _; simp
  have hTpair : C.filter (fun m => m / 2 = e (Sum.inr (i, x)) / 2) =
      ({Sum.inr (i, true), Sum.inr (i, false)} : Finset (Trace.TV P)).image e := by
    ext m
    simp only [mem_filter, mem_image, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hmC, hm⟩
      have hm' := hmC
      rw [hCimg] at hm'
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hm'
      obtain ⟨⟨k, y⟩, -, rfl⟩ := mem_image.1 hw
      rw [hediv, hediv] at hm
      have hk : k = i := Fin.ext (by omega)
      subst hk
      exact ⟨Sum.inr (k, y), by cases y <;> simp, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have hwC : e w ∈ C := by
        rw [hCimg]; rcases hw with rfl | rfl <;> exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ _))
      refine ⟨hwC, ?_⟩
      rcases hw with rfl | rfl <;> rw [hediv, hediv]
  have hTC : C.filter (fun m => m / 2 = e (Sum.inr (i, x)) / 2) ⊆ C := filter_subset _ _
  have hcut : cut R (C.filter fun m => m / 2 = e (Sum.inr (i, x)) / 2) = 17 := by
    rw [hres' _ hTC, hTpair, hbr]
    have := hunion {i}
    simp only [singleton_biUnion, card_singleton, mul_one] at this
    unfold Trace.enter at this
    rw [show ({Sum.inr (i, true), Sum.inr (i, false)} : Finset (Trace.TV P))ᶜ =
      univ \ {Sum.inr (i, true), Sum.inr (i, false)} by ext; simp] at this ⊢
    exact_mod_cast this
  refine ⟨by rw [← hT]; exact hreg, ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, fun Y hY => ?_⟩, hcut⟩
  · intro m hm; exact mem_insert_of_mem (hTC hm)
  · rw [hTpair]; exact (insert_nonempty _ _).image _
  · exact fun h => h0C (hTC h)
  · exact mem_filter.2 ⟨hnC, rfl⟩
  · obtain ⟨⟨hYV, hYne, hY0⟩, -⟩ := hY
    have hYC : Y ⊆ C := by
      intro m hm
      have := hYV hm
      simp only [R, mem_insert] at this
      rcases this with h | h
      · exact absurd (h ▸ hm) hY0
      · exact h
    rw [hcut, hcutX Y hYC]
    have hne : (Pv.filter fun v => e v ∈ Y).Nonempty := by
      obtain ⟨m, hm⟩ := hYne
      have : m ∈ (Pv.filter fun v => e v ∈ Y).image e := (hpre Y hYC) ▸ hm
      obtain ⟨w, hw, -⟩ := mem_image.1 this
      exact ⟨w, hw⟩
    have hr : (Sum.inl false : Trace.TV P) ∉ Pv.filter fun v => e v ∈ Y := fun h => by
      simpa using hright Y _ h
    exact_mod_cast h17 _ hr hne

-- Prove2me | solution 1 for Erdos128.not_denseOnHalves_of_hom_normalised
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:49:31.877688+00:00
-- url     : https://prove2.me/submissions/684823c8-d1ce-4d5c-97a0-83d20c23e83d

import Mathlib
import Definitions.hex_ca.hex_8f.Def_E128_Blowup
import Theorems.hex_39.hex_fc.Thm_Erdos128_not_denseOnHalves_of_isIndepSet
import Theorems.hex_f9.hex_b9.Thm_Erdos128_blowup_arith
import Theorems.hex_ca.hex_c0.Thm_Erdos128_induce_edgeSet_ncard_le_mul

open Erdos128
open SimpleGraph Finset
theorem solution {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : G →g cycleGraph 5)
    (hmax : ∀ j, classCard f (j - 1) + classCard f (j + 1) ≤ classCard f (-1) + classCard f 1)
    (hle : classCard f 1 ≤ classCard f (-1)) : ¬ DenseOnHalves G := by
  classical
  set b := classCard f with hb
  have e4 : (-1 : Fin 5) = 4 := rfl
  have h3 : b 2 + b 4 ≤ b 4 + b 1 := hmax 3
  have h4 : b 3 + b 0 ≤ b 4 + b 1 := hmax 4
  rw [e4] at hle
  -- the classes
  let C : Fin 5 → Finset V := fun k => {v | f v = k}
  have hC : ∀ k, (C k).card = b k := fun k => by
    simp only [C, hb, classCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hCmem : ∀ k v, v ∈ C k ↔ f v = k := fun k v => by simp [C]
  have hn : Fintype.card V = b 0 + b 1 + b 2 + b 3 + b 4 := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_coe.2
      (mem_univ _)), Fin.sum_univ_five]
    simp only [← hC, C]
  have hdisj : ∀ {j k}, j ≠ k → Disjoint (C j) (C k) := fun hjk => by
    rw [Finset.disjoint_left]
    intro v hj hk
    exact hjk ((hCmem _ v).1 hj ▸ (hCmem _ v).1 hk)
  intro hG
  by_cases hs : 2 * (b 1 + b 4) + 1 ≥ Fintype.card V
  · -- `A₁ ∪ A₄` is an independent half
    apply not_denseOnHalves_of_isIndepSet (s := ((C 1 ∪ C 4 : Finset V) : Set V)) _ _ hG
    · intro p hp q hq _ hpq
      have hp' : f p = 1 ∨ f p = 4 := by simpa [hCmem] using hp
      have hq' : f q = 1 ∨ f q = 4 := by simpa [hCmem] using hq
      have := f.map_rel hpq
      revert this
      rcases hp' with h | h <;> rcases hq' with h' | h' <;> rw [h, h'] <;> decide
    · rw [Set.ncard_coe_finset, card_union_of_disjoint (hdisj (by decide)), hC, hC]
      omega
  · -- add `t` vertices of `A₂`
    obtain ⟨h2t, hcost⟩ := blowup_arith _ _ _ _ _ h3 h4 hle (by omega)
    set t := (b 0 + b 1 + b 2 + b 3 + b 4) / 2 - (b 1 + b 4) with ht
    obtain ⟨T, hTC, hTcard⟩ := exists_subset_card_eq (s := C 2) (n := t) (by rw [hC]; omega)
    have hdT : ∀ k, k ≠ 2 → Disjoint (C k) T := fun k hk =>
      (hdisj hk).mono_right hTC
    let S : Finset V := C 4 ∪ C 1 ∪ T
    have hScard : S.card = b 4 + b 1 + t := by
      rw [card_union_of_disjoint, card_union_of_disjoint (hdisj (by decide)), hC, hC, hTcard]
      exact disjoint_union_left.2 ⟨hdT 4 (by decide), hdT 1 (by decide)⟩
    have hdense := hG (S : Set V) (by rw [Set.ncard_coe_finset, hScard]; omega)
    have hedges : (G.induce (S : Set V)).edgeSet.ncard ≤ t * b 1 := by
      have := induce_edgeSet_ncard_le_mul (G := G) (S := (S : Set V)) (T := (T : Set V))
        (Y := (C 1 : Set V)) T.finite_toSet (C 1).finite_toSet ?_
      · rwa [Set.ncard_coe_finset, Set.ncard_coe_finset, hTcard, hC] at this
      intro p hp q hq hpq
      have hp' : f p = 4 ∨ f p = 1 ∨ p ∈ T := by simpa [S, hCmem, or_assoc] using hp
      have hq' : f q = 4 ∨ f q = 1 ∨ q ∈ T := by simpa [S, hCmem, or_assoc] using hq
      have hadj := f.map_rel hpq
      have hT2 : ∀ x ∈ T, f x = 2 := fun x hx => (hCmem 2 x).1 (hTC hx)
      simp only [mem_coe, hCmem]
      rcases hp' with h | h | h <;> rcases hq' with h' | h' | h'
      all_goals first
        | (exfalso; revert hadj; rw [h, h']; decide)
        | (exfalso; revert hadj; rw [h, hT2 _ h']; decide)
        | (exfalso; revert hadj; rw [hT2 _ h, h']; decide)
        | (exfalso; revert hadj; rw [hT2 _ h, hT2 _ h']; decide)
        | (left; exact ⟨h, h'⟩)
        | (right; exact ⟨h, h'⟩)
    rw [hn] at hdense
    omega

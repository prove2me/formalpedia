-- Prove2me | solution 1 for MarkovScattering.orders_union_eq
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:15:03.833039+00:00
-- url     : https://prove2.me/submissions/0e4ffd99-45d2-4d53-8188-907eac3aea8c

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Definitions.hex_f6.hex_09.Def_MarkovScatteringPlanar_Interleavings
import Definitions.hex_d6.hex_11.Def_MarkovScatteringPlanar_Orderings

open scoped BigOperators

namespace MarkovScattering

variable {V K : Type*} [DecidableEq V]

private theorem cons_mem_shuffles_left {a : V} {u v l : List V} (hl : l ∈ shuffles u v) :
    a :: l ∈ shuffles (a :: u) v := by
  cases v with
  | nil => simpa using hl
  | cons b v => rw [shuffles]; exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨l, hl, rfl⟩)

private theorem cons_mem_shuffles_right {b : V} {u v l : List V} (hl : l ∈ shuffles u v) :
    b :: l ∈ shuffles u (b :: v) := by
  cases u with
  | nil => simpa using hl
  | cons a u => rw [shuffles]; exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨l, hl, rfl⟩)

private theorem mem_shuffles_partition (p : V → Bool) (l : List V) :
    l ∈ shuffles (l.filter p) (l.filter (fun x => !(p x))) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a with
    | false => simpa [List.filter_cons, hp] using cons_mem_shuffles_right (b := a) ih
    | true => simpa [List.filter_cons, hp] using cons_mem_shuffles_left (a := a) ih

end MarkovScattering

set_option autoImplicit false

open MarkovScattering
open scoped BigOperators
open MarkovScattering
variable {V K : Type*} [DecidableEq V]
theorem solution (A B : Finset V) (hAB : Disjoint A B) :
    orders (A ∪ B) = ((orders A) ×ˢ (orders B)).biUnion
      (fun uv => shuffles uv.1 uv.2) := by
  ext l
  rw [mem_orders, Finset.mem_biUnion]
  constructor
  · rintro ⟨hn, he⟩
    let p : V → Bool := fun x => decide (x ∈ A)
    refine ⟨(l.filter p, l.filter (fun x => !(p x))), Finset.mem_product.mpr ⟨?_, ?_⟩,
      mem_shuffles_partition p l⟩
    · apply (mem_orders _ _).mpr
      refine ⟨hn.filter _, ?_⟩
      ext x
      simp only [List.mem_toFinset, List.mem_filter, p, decide_eq_true_eq]
      have hl : x ∈ l ↔ x ∈ A ∪ B := by rw [← he, List.mem_toFinset]
      rw [hl, Finset.mem_union]
      tauto
    · apply (mem_orders _ _).mpr
      refine ⟨hn.filter _, ?_⟩
      ext x
      simp only [List.mem_toFinset, List.mem_filter, p, Bool.not_eq_true', decide_eq_false_iff_not]
      have hl : x ∈ l ↔ x ∈ A ∪ B := by rw [← he, List.mem_toFinset]
      rw [hl, Finset.mem_union]
      constructor
      · rintro ⟨ha | hb, hn⟩
        · exact (hn ha).elim
        · exact hb
      · intro hb
        exact ⟨Or.inr hb, fun ha => Finset.disjoint_left.mp hAB ha hb⟩
  · rintro ⟨⟨u, v⟩, huv, hl⟩
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    obtain ⟨hnu, heu⟩ := (mem_orders A u).mp hu
    obtain ⟨hnv, hev⟩ := (mem_orders B v).mp hv
    refine ⟨(perm_of_mem_shuffles u v hl).nodup_iff.mpr ?_, ?_⟩
    · rw [List.nodup_append']
      refine ⟨hnu, hnv, ?_⟩
      intro x hxu hxv
      have ha : x ∈ A := heu ▸ List.mem_toFinset.mpr hxu
      have hb : x ∈ B := hev ▸ List.mem_toFinset.mpr hxv
      exact Finset.disjoint_left.mp hAB ha hb
    · rw [toFinset_of_mem_shuffles hl, heu, hev]

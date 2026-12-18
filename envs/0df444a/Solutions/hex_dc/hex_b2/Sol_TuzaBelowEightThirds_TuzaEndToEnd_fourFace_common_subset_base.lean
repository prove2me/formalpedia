-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.fourFace_common_subset_base
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:06.445148+00:00
-- url     : https://prove2.me/submissions/37b8c83a-e43c-4a55-8c95-2b5e528f53af

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {T₁ T₂ T₃ T₄ : Finset V}
    (fc : FourFaceCase V T₁ T₂ T₃ T₄) {e : Sym2 V}
    (h13 : e ∈ triEdges T₁ ∪ triEdges T₃)
    (h14 : e ∈ triEdges T₁ ∪ triEdges T₄)
    (h24 : e ∈ triEdges T₂ ∪ triEdges T₄) :
    e ∈ fourFaceBase fc := by
  cases fc with
  | case1 v w c d x z hvw hvc hvd hvx hvz hwc hwd hwx hwz hcd hcx hcz hdx hdz hxz hT₁ hT₂ hT₃ hT₄ =>
    rw [hT₁, hT₃, triEdges_triple hvc hvx hcx, triEdges_triple hvw hvd hwd] at h13
    rw [hT₁, hT₄, triEdges_triple hvc hvx hcx, triEdges_triple hwd hwz hdz] at h14
    rw [hT₂, hT₄, triEdges_triple hvw hvc hwc, triEdges_triple hwd hwz hdz] at h24
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h13 h14 h24
    simp only [fourFaceBase, Finset.mem_insert, Finset.mem_singleton]
    rcases h13 with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    · exact Or.inl rfl
    · rcases h24 with (h | h | h) | (h | h | h) <;>
        (rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all)
    · rcases h24 with (h | h | h) | (h | h | h) <;>
        (rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all)
    · rcases h14 with (h | h | h) | (h | h | h) <;>
        (rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all)
    · rcases h14 with (h | h | h) | (h | h | h) <;>
        (rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all)
    · exact Or.inr rfl
  | case2 v w c d x hvw hvc hvd hvx hwc hwd hwx hcd hcx hdx hT₁ hT₂ hT₃ hT₄ =>
    rw [hT₁, hT₃, triEdges_triple hvc hvx hcx, triEdges_triple hvw hvd hwd] at h13
    rw [hT₁, hT₄, triEdges_triple hvc hvx hcx, triEdges_triple hwd hwx hdx] at h14
    rw [hT₂, hT₄, triEdges_triple hvw hvc hwc, triEdges_triple hwd hwx hdx] at h24
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h13 h14 h24
    simp only [fourFaceBase, Finset.mem_insert, Finset.mem_singleton]
    rcases h13 with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · rcases h14 with (h | h | h) | (h | h | h) <;>
        (rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all)
    · rcases h14 with (h | h | h) | (h | h | h) <;>
        (rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all)
    · exact Or.inr (Or.inr (Or.inr rfl))
  | case3 v w c d x z hvw hvc hvd hvx hvz hwc hwd hwx hwz hcd hcx hcz hdx hdz hxz hT₁ hT₂ hT₃ hT₄ =>
    rw [hT₁, hT₃, triEdges_triple hvc hvx hcx, triEdges_triple hvw hvd hwd] at h13
    rw [hT₁, hT₄, triEdges_triple hvc hvx hcx, triEdges_triple hvd hvz hdz] at h14
    rw [hT₂, hT₄, triEdges_triple hvw hvc hwc, triEdges_triple hvd hvz hdz] at h24
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h13 h14 h24
    simp only [fourFaceBase, Finset.mem_insert, Finset.mem_singleton]
    rcases h13 with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    · exact Or.inl rfl
    · rcases h24 with (h | h | h) | (h | h | h) <;>
        (rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all)
    · rcases h24 with (h | h | h) | (h | h | h) <;>
        (rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all)
    · rcases h14 with (h | h | h) | (h | h | h) <;>
        (rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all)
    · exact Or.inr rfl
    · rcases h14 with (h | h | h) | (h | h | h) <;>
        (rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all)

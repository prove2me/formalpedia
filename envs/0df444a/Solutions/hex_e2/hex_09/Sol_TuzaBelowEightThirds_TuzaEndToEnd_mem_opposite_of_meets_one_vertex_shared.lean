-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.mem_opposite_of_meets_one_vertex_shared
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:07.281492+00:00
-- url     : https://prove2.me/submissions/ba3c3d09-3b0b-49a0-8ad4-c8dbadda2315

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

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {T T₁ T₄ : Finset V} {v c x d z : V}
    (hT : T.card = 3) (hT₁ : T₁ = {v, c, x}) (hT₄ : T₄ = {v, d, z})
    (hvc : v ≠ c) (hvx : v ≠ x) (hcx : c ≠ x)
    (hvd : v ≠ d) (hvz : v ≠ z) (hdz : d ≠ z)
    (hcd : c ≠ d) (hcz : c ≠ z) (hxd : x ≠ d) (hxz : x ≠ z)
    (h1 : ¬ Disjoint (triEdges T) (triEdges T₁))
    (h4 : ¬ Disjoint (triEdges T) (triEdges T₄))
    (hno_vc : s(v, c) ∉ triEdges T)
    (hno_vd : s(v, d) ∉ triEdges T) :
    s(x, z) ∈ triEdges T := by
  rw [Finset.not_disjoint_iff] at h1 h4
  obtain ⟨e₁, he₁T, he₁1⟩ := h1
  obtain ⟨e₄, he₄T, he₄4⟩ := h4
  obtain ⟨a₁, ha₁1, b₁, hb₁1, hab₁, hEq₁⟩ := mem_triEdges_iff.mp he₁1
  obtain ⟨a₄, ha₄4, b₄, hb₄4, hab₄, hEq₄⟩ := mem_triEdges_iff.mp he₄4
  have hpair_inter : ¬ Disjoint ({a₁, b₁} : Finset V) {a₄, b₄} := by
    intro hdisj
    have hsub : ({a₁, b₁} : Finset V) ∪ {a₄, b₄} ⊆ T := by
      intro y hy
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with (rfl | rfl) | (rfl | rfl)
      · exact mem_of_mem_edge_of_mem_triEdges he₁T (hEq₁ ▸ by simp)
      · exact mem_of_mem_edge_of_mem_triEdges he₁T (hEq₁ ▸ by simp)
      · exact mem_of_mem_edge_of_mem_triEdges he₄T (hEq₄ ▸ by simp)
      · exact mem_of_mem_edge_of_mem_triEdges he₄T (hEq₄ ▸ by simp)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hab₁, Finset.card_pair hab₄, hT] at hcard
    omega
  rw [Finset.not_disjoint_iff] at hpair_inter
  obtain ⟨w, hw1, hw4⟩ := hpair_inter
  have hwT1 : w ∈ T₁ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
    rcases hw1 with rfl | rfl <;> assumption
  have hwT4 : w ∈ T₄ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw4
    rcases hw4 with rfl | rfl <;> assumption
  have hwv : w = v := by
    rw [hT₁] at hwT1; rw [hT₄] at hwT4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwT1 hwT4
    rcases hwT1 with rfl | rfl | rfl <;> rcases hwT4 with h | h | h
    · rfl
    · exact (hvd h).elim
    · exact (hvz h).elim
    · exact (hvc h.symm).elim
    · exact (hcd h).elim
    · exact (hcz h).elim
    · exact (hvx h.symm).elim
    · exact (hxd h).elim
    · exact (hxz h).elim
  subst w
  have hv_e1 : v ∈ e₁ := by
    rw [← hEq₁, Sym2.mem_iff]
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hw1
  have hv_e4 : v ∈ e₄ := by
    rw [← hEq₄, Sym2.mem_iff]
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hw4
  rw [hT₁, triEdges_triple hvc hvx hcx] at he₁1
  rw [hT₄, triEdges_triple hvd hvz hdz] at he₄4
  have hxT : x ∈ T := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he₁1
    rcases he₁1 with rfl | rfl | rfl
    · exact (hno_vc he₁T).elim
    · exact mem_of_mem_edge_of_mem_triEdges he₁T (by simp)
    · rw [Sym2.mem_iff] at hv_e1
      rcases hv_e1 with h | h
      · exact (hvc h).elim
      · exact (hvx h).elim
  have hzT : z ∈ T := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he₄4
    rcases he₄4 with rfl | rfl | rfl
    · exact (hno_vd he₄T).elim
    · exact mem_of_mem_edge_of_mem_triEdges he₄T (by simp)
    · rw [Sym2.mem_iff] at hv_e4
      rcases hv_e4 with h | h
      · exact (hvd h).elim
      · exact (hvz h).elim
  exact mem_triEdges_mk_iff.mpr ⟨hxT, hzT, hxz⟩

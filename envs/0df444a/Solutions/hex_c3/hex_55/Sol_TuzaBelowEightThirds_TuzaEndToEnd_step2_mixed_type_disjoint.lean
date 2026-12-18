-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.step2_mixed_type_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:03:29.668781+00:00
-- url     : https://prove2.me/submissions/1cda4462-95d8-4890-8c4e-8fd6a901cf52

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
import Definitions.hex_c2.hex_d0.Def_TuzaBelowEightThirds_TuzaAppendixC
import Theorems.hex_c0.hex_82.Thm_TuzaBelowEightThirds_TuzaEndToEnd_exists_common_vertex_of_mem_triEdges

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}

theorem solution (mp : MarkedPacking G₀)
    {J T T' σ : Finset V} {u : TetData V} {a b z x : V}
    (hJ : J.card = 3)
    (hTN : T ∈ mp.N) (hT'N : T' ∈ mp.N) (hne : T ≠ T')
    (huU : u ∈ mp.U) (hσ : σ ∈ triMarksOf mp T')
    (hab : a ≠ b) (haz : a ≠ z) (hax : a ≠ x)
    (hbz : b ≠ z) (hbx : b ≠ x) (hzx : z ≠ x)
    (huverts : u.verts = {a, b, z, x}) (hTeq : T = {a, b, z})
    (hdes : (u.desig1 = s(a, b) ∧ u.desig2 = s(z, x)) ∨
      (u.desig1 = s(z, x) ∧ u.desig2 = s(a, b)))
    (huOwner : tetEdges u.verts ∩ packEdges mp.N = triEdges T)
    (hazJ : s(a, z) ∈ triEdges J)
    (hT'J : ¬ Disjoint (triEdges J) (triEdges T')) :
    Disjoint (triEdges ({b, z, x} : Finset V)) (triEdges σ) := by
  have hσM : σ ∈ mp.M := (Finset.mem_filter.mp hσ).1
  have hσcard : σ.card = 3 := (mp.M_packing.1 σ hσM).card_eq
  rw [triEdges_triple hbz hbx hzx, Finset.disjoint_left]
  intro e heRT heσ
  simp only [Finset.mem_insert, Finset.mem_singleton] at heRT
  rcases heRT with rfl | rfl | rfl
  · -- Case `e = s(b, z)`: occupied by `T ≠ T'`, so cannot lie in `σ` (owned by `T'`)
    have hbzT : s(b, z) ∈ triEdges T := by
      rw [hTeq]
      exact mem_triEdges_mk_iff.mpr ⟨by simp, by simp, hbz⟩
    have hσT : σ ∈ triMarksOf mp T :=
      Finset.mem_filter.mpr ⟨hσM, Finset.not_disjoint_iff.mpr ⟨s(b, z), heσ, hbzT⟩⟩
    exact hne (tri_owner_eq_of_mem mp hTN hT'N hσT hσ)
  · -- Case `e = s(b, x)`: spine of `σ` meets `{b, x}` at `w`, `J ∩ T'` meets `{a, z}` at `y`,
    -- giving edge `s(w, y) ∈ triEdges T' ∩ tetEdges u.verts ⊆ triEdges T`, contradicting `T ≠ T'`
    obtain ⟨es, hesσ, hesT'⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hσ).2
    obtain ⟨w, hw_es, hw_bx⟩ := exists_common_vertex_of_mem_triEdges hσcard hesσ heσ
    have hwT' : w ∈ T' := mem_of_mem_edge_of_mem_triEdges hesT' hw_es
    obtain ⟨eJ, heJJ, heJT'⟩ := Finset.not_disjoint_iff.mp hT'J
    obtain ⟨y, hy_eJ, hy_az⟩ := exists_common_vertex_of_mem_triEdges hJ heJJ hazJ
    have hyT' : y ∈ T' := mem_of_mem_edge_of_mem_triEdges heJT' hy_eJ
    rw [Sym2.mem_iff] at hw_bx hy_az
    have hwy : w ≠ y := by
      rcases hw_bx with rfl | rfl <;> rcases hy_az with rfl | rfl
      · exact hab.symm
      · exact hbz
      · exact hax.symm
      · exact hzx.symm
    have hwu : w ∈ u.verts := by
      rw [huverts]
      rcases hw_bx with rfl | rfl <;> simp
    have hyu : y ∈ u.verts := by
      rw [huverts]
      rcases hy_az with rfl | rfl <;> simp
    have hswy_T' : s(w, y) ∈ triEdges T' := mem_triEdges_mk_iff.mpr ⟨hwT', hyT', hwy⟩
    have hswy_u : s(w, y) ∈ tetEdges u.verts := mem_tetEdges_mk_iff.mpr ⟨hwu, hyu, hwy⟩
    have hswy_T : s(w, y) ∈ triEdges T :=
      huOwner ▸ Finset.mem_inter.mpr ⟨hswy_u, mem_packEdges_iff.mpr ⟨T', hT'N, hswy_T'⟩⟩
    exact hne (owner_eq_of_mem_triEdges mp.N_packing hTN hT'N hswy_T hswy_T')
  · -- Case `e = s(z, x)`: designated edge of `u`, so cannot lie in `packEdges mp.M`
    have hzx_notM : s(z, x) ∉ packEdges mp.M := by
      rcases hdes with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 ▸ mp.U_desig2_notMem_M u huU
      · exact h1 ▸ mp.U_desig1_notMem_M u huU
    exact hzx_notM (mem_packEdges_iff.mpr ⟨σ, hσM, heσ⟩)

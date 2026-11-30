-- Prove2me | solution 1 for SimpleGraph.degree_add_degree_le_card_commonNeighbors_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T19:32:32.919562+00:00
-- url     : https://prove2.me/submissions/65a5c50d-5e35-4d39-b1ba-b6f0f02a49b4

module
public import Definitions.hex_eb.hex_bb.Def_RamseyReservoir_Bireservoir
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Definitions.hex_c2.hex_92.Def_RamseyReservoir_Book
public import Theorems.hex_a7.hex_a8.Thm_SimpleGraph_card_commonNeighbors_eq_card_filter
public import Theorems.hex_aa.hex_82.Thm_SimpleGraph_Bireservoir_bluePivot_blue
public import Theorems.hex_e5.hex_9b.Thm_SimpleGraph_Bireservoir_bluePivot_pool
public import Theorems.hex_9b.hex_0a.Thm_SimpleGraph_Bireservoir_bluePivot_red
public import Theorems.hex_fe.hex_0b.Thm_SimpleGraph_Bireservoir_ofPool_blue
public import Theorems.hex_ad.hex_e4.Thm_SimpleGraph_Bireservoir_ofPool_pool
public import Theorems.hex_57.hex_6e.Thm_SimpleGraph_Bireservoir_ofPool_red
public import Theorems.hex_db.hex_a4.Thm_SimpleGraph_Bireservoir_redPivot_blue
public import Theorems.hex_75.hex_0a.Thm_SimpleGraph_Bireservoir_redPivot_pool
public import Theorems.hex_18.hex_a2.Thm_SimpleGraph_Bireservoir_redPivot_red
public import Theorems.hex_b2.hex_c3.Thm_SimpleGraph_Bireservoir_toBlue_pool
public import Theorems.hex_02.hex_03.Thm_SimpleGraph_Bireservoir_toBlue_spine
public import Theorems.hex_09.hex_c6.Thm_SimpleGraph_Bireservoir_toRed_pool
public import Theorems.hex_6e.hex_49.Thm_SimpleGraph_Bireservoir_toRed_spine
public import Theorems.hex_ac.hex_2f.Thm_SimpleGraph_Reservoir_ofPool_pool
public import Theorems.hex_42.hex_b0.Thm_SimpleGraph_Reservoir_ofPool_spine
public import Theorems.hex_18.hex_89.Thm_SimpleGraph_Reservoir_pivot_pool
public import Theorems.hex_79.hex_8c.Thm_SimpleGraph_Reservoir_pivot_spine
attribute [local simp] SimpleGraph.Bireservoir.bluePivot_blue
attribute [local simp] SimpleGraph.Bireservoir.bluePivot_pool
attribute [local simp] SimpleGraph.Bireservoir.bluePivot_red
attribute [local simp] SimpleGraph.Bireservoir.ofPool_blue
attribute [local simp] SimpleGraph.Bireservoir.ofPool_pool
attribute [local simp] SimpleGraph.Bireservoir.ofPool_red
attribute [local simp] SimpleGraph.Bireservoir.redPivot_blue
attribute [local simp] SimpleGraph.Bireservoir.redPivot_pool
attribute [local simp] SimpleGraph.Bireservoir.redPivot_red
attribute [local simp] SimpleGraph.Bireservoir.toBlue_pool
attribute [local simp] SimpleGraph.Bireservoir.toBlue_spine
attribute [local simp] SimpleGraph.Bireservoir.toRed_pool
attribute [local simp] SimpleGraph.Bireservoir.toRed_spine
attribute [local simp] SimpleGraph.Reservoir.ofPool_pool
attribute [local simp] SimpleGraph.Reservoir.ofPool_spine
attribute [local simp] SimpleGraph.Reservoir.pivot_pool
attribute [local simp] SimpleGraph.Reservoir.pivot_spine



set_option autoImplicit true
@[expose] public section
public section
open Finset
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
variable [Fintype V] [DecidableRel G.Adj]
namespace SimpleGraph
theorem _root_.solution (u v : V) :
    G.degree u + G.degree v ≤ Fintype.card (G.commonNeighbors u v) + Fintype.card V := by
  classical
  have h1 := card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  have h2 : #(G.neighborFinset u ∪ G.neighborFinset v) ≤ Fintype.card V := card_le_univ _
  have h3 : G.neighborFinset u ∩ G.neighborFinset v =
      ({w | G.Adj u w ∧ G.Adj v w} : Finset V) := by
    ext; simp
  rw [card_commonNeighbors_eq_card_filter, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree, ← h3]
  omega
end SimpleGraph

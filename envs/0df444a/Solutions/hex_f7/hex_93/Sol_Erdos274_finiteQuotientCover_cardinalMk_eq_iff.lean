-- Prove2me | solution 1 for Erdos274.finiteQuotientCover_cardinalMk_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:35.442882+00:00
-- url     : https://prove2.me/submissions/e9e23aee-33ec-4ae6-9e5e-a20e0dbbaab2

module
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Definitions.hex_c0.hex_56.Def_Erdos274_ExactCovering_Fibers
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
public import Theorems.hex_bb.hex_f1.Thm_Erdos274_subgroup_cardinalMk_eq_iff_index_eq
public import Theorems.hex_64.hex_10.Thm_Erdos274_Group_ExactCovering_finiteQuotientCover_part_index


set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] [Finite G] {ι : Type v} [Fintype ι]
variable {ι : Type v} [Fintype ι]
namespace Erdos274
theorem _root_.solution
    (P : Group.ExactCovering G ι) (i j : ι) :
    #(P.finiteQuotientCover.parts i) = #(P.finiteQuotientCover.parts j) ↔
      #(P.parts i) = #(P.parts j) := by
  rw [subgroup_cardinalMk_eq_iff_index_eq,
    P.finiteQuotientCover_part_index i, P.finiteQuotientCover_part_index j,
    subgroup_cardinalMk_eq_iff_index_eq]
end Erdos274

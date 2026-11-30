-- Prove2me | solution 1 for Erdos274.exactCovering_nontrivial_of_one_lt_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:20:35.08547+00:00
-- url     : https://prove2.me/submissions/6cb9b421-5e69-40db-9e6f-751ff365eb85

module
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Theorems.hex_ee.hex_e1.Thm_Erdos274_Group_ExactCovering_coset_nonempty


set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
namespace Erdos274
theorem _root_.solution
    (P : Group.ExactCovering G ι) (hι : 1 < Fintype.card ι) : Nontrivial G := by
  rw [← not_subsingleton_iff_nontrivial]
  intro hsub
  let : Subsingleton G := hsub
  let : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hι
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨x, hxi⟩ := P.coset_nonempty i
  obtain ⟨y, hyj⟩ := P.coset_nonempty j
  have hxj : x ∈ P.reps j • (P.parts j : Set G) := by
    simpa only [Subsingleton.elim x y] using hyj
  exact (Set.disjoint_left.mp
    (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij)) hxi hxj
end Erdos274

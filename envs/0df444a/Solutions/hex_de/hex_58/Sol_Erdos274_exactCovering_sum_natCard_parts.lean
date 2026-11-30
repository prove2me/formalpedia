-- Prove2me | solution 1 for Erdos274.exactCovering_sum_natCard_parts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:13.357802+00:00
-- url     : https://prove2.me/submissions/7ada1cc1-c468-4de0-b819-dd578f13bc8f

module
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Definitions.hex_c0.hex_56.Def_Erdos274_ExactCovering_Fibers
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume

set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] [Finite G] {ι : Type v} [Fintype ι]
variable {ι : Type v} [Fintype ι]
namespace Erdos274
theorem _root_.solution (P : Group.ExactCovering G ι) :
    ∑ i, Nat.card (P.parts i) = Nat.card G := by
  classical
  have hpairwise : Pairwise (fun i j ↦
      Disjoint (P.reps i • (P.parts i : Set G))
        (P.reps j • (P.parts j : Set G))) :=
    fun i j hij ↦ P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij
  have hcount := Set.ncard_iUnion_of_finite
    (fun _ ↦ Set.finite_univ.subset (Set.subset_univ _)) hpairwise
  rw [P.covers, Set.ncard_univ, finsum_eq_sum_of_fintype] at hcount
  simpa only [← Nat.card_coe_set_eq, Set.natCard_smul_set, SetLike.coe_sort_coe]
    using hcount.symm
end Erdos274

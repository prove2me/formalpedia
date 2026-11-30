-- Prove2me | Theorems.hex_1c.hex_cc.Thm_Erdos274_Group_ExactCovering_map_leftCosets_pairwiseDisjoint_iff_ker_le
-- name    : Erdos274.Group.ExactCovering.map_leftCosets_pairwiseDisjoint_iff_ker_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:51.749697+00:00
-- url     : https://prove2.me/theorems/1ccc1abf-96ba-4a53-8ea9-b6b15ae21524
-- title:
--   Exact Covering: map left Cosets pairwise Disjoint iff ker le
-- statement:
--   Mapped selected left cosets are pairwise disjoint exactly when the homomorphism kernel lies in
--   every participating subgroup. Surjectivity is needed for quotient coverage, but not for this
--   exactness criterion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Quotient.lean#L73-L124
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Quotient.lean#L73-L124

module
public import Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
open Erdos274.Group Erdos274.Group.ExactCovering
variable (P : Group.ExactCovering G ι)
variable (P : Group.ExactCovering G ι)

theorem Erdos274.Group.ExactCovering.map_leftCosets_pairwiseDisjoint_iff_ker_le
    {Q : Type*} [Group Q] (f : G →* Q) :
    (Set.univ : Set ι).PairwiseDisjoint (fun j ↦
      f (P.reps j) • ((P.parts j).map f : Set Q)) ↔
      ∀ j, f.ker ≤ P.parts j := by sorry

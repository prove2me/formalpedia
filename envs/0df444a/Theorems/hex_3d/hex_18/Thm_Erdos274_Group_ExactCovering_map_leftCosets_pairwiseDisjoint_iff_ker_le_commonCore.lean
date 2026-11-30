-- Prove2me | Theorems.hex_3d.hex_18.Thm_Erdos274_Group_ExactCovering_map_leftCosets_pairwiseDisjoint_iff_ker_le_commonCore
-- name    : Erdos274.Group.ExactCovering.map_leftCosets_pairwiseDisjoint_iff_ker_le_commonCore
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:17.994464+00:00
-- url     : https://prove2.me/theorems/3d189d45-4953-507f-bf13-3a30d19d9a79
-- title:
--   Exact Covering: map left Cosets pairwise Disjoint iff ker le common Core
-- statement:
--   Since a homomorphism kernel is normal, the kernel-containment criterion is equivalently
--   containment in the cover's common normal core.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Quotient.lean#L128-L139
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Quotient.lean#L128-L139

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

theorem Erdos274.Group.ExactCovering.map_leftCosets_pairwiseDisjoint_iff_ker_le_commonCore
    {Q : Type*} [Group Q] (f : G →* Q) :
    (Set.univ : Set ι).PairwiseDisjoint (fun j ↦
      f (P.reps j) • ((P.parts j).map f : Set Q)) ↔
      f.ker ≤ P.commonCore := by sorry

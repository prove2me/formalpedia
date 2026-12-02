-- Prove2me | Theorems.hex_3f.hex_b0.Thm_GraphCoveringTheory_coverProjection_isCovering
-- name    : GraphCoveringTheory.coverProjection_isCovering
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:02:39.940057+00:00
-- url     : https://prove2.me/theorems/3fb0d4b7-689c-595a-9e54-05baf7e00396
-- title:
--   Graph Covering Theory: cover Projection is Covering
-- statement:
--   The Graph Covering Theory construction uses the cover Projection is Covering property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/GraphCoveringTheory/SchreierCover.lean#L77-L96
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/GraphCoveringTheory/SchreierCover.lean#L77-L96

import Mathlib.CategoryTheory.Action
import Mathlib.Combinatorics.Quiver.Covering
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Definitions.hex_d3.hex_fd.Def_GraphCoveringTheory_SchreierCover
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open GraphCoveringTheory

theorem GraphCoveringTheory.coverProjection_isCovering (α : Type u) (A : Type u)
    [MulAction (FreeGroup α) A] :
    (coverProjection α A).IsCovering := by sorry

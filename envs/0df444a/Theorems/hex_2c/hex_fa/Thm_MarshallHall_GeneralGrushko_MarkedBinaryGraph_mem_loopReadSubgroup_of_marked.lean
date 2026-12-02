-- Prove2me | Theorems.hex_2c.hex_fa.Thm_MarshallHall_GeneralGrushko_MarkedBinaryGraph_mem_loopReadSubgroup_of_marked
-- name    : MarshallHall.GeneralGrushko.MarkedBinaryGraph.mem_loopReadSubgroup_of_marked
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:15:00.169153+00:00
-- url     : https://prove2.me/theorems/2cfab04f-542d-50c6-903b-96d47da47072
-- title:
--   Marked Binary Graph: mem loop Read Subgroup of marked
-- statement:
--   The Marked Binary Graph construction uses the mem loop Read Subgroup of marked property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L802-L804
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L802-L804

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} {V : Type v} [Group G] [Group H] [Quiver V]
  [HasInvolutiveReverse V]
open MarshallHall.GeneralGrushko.MarkedBinaryGraph
variable (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)

theorem MarshallHall.GeneralGrushko.MarkedBinaryGraph.mem_loopReadSubgroup_of_marked (i : Fin n) :
    M.read i ∈ M.loopReadSubgroup := by sorry

-- Prove2me | Theorems.hex_2d.hex_b4.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_loopNielsenStep_read_closure_eq
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.loopNielsenStep_read_closure_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:16:35.495846+00:00
-- url     : https://prove2.me/theorems/2db48818-b752-54ed-8e63-3202d20d6e9c
-- title:
--   Binary Labelling: loop Nielsen Step read closure eq
-- statement:
--   The Binary Labelling construction uses the loop Nielsen Step read closure eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L725-L729
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L725-L729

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
open MarshallHall.GeneralGrushko.BinaryLabelling
variable (L : BinaryLabelling (G := G) (H := H) (V := V))

theorem MarshallHall.GeneralGrushko.BinaryLabelling.loopNielsenStep_read_closure_eq {b : V} {n : ℕ}
    {x y : Fin n → Path b b} (h : LoopNielsenStep x y) :
    Subgroup.closure (Set.range (L.loopRead x)) =
      Subgroup.closure (Set.range (L.loopRead y)) := by sorry

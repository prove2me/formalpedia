-- Prove2me | Theorems.hex_45.hex_3c.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_SymmRunChain_pieceColors_isChain
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.SymmRunChain.pieceColors_isChain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:14:41.480445+00:00
-- url     : https://prove2.me/theorems/453c9da4-7c56-5ae7-809c-8d668bd2ed7e
-- title:
--   Symm Run Chain: piece Colors is Chain
-- statement:
--   The Symm Run Chain construction uses the piece Colors is Chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L374-L381
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L374-L381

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

theorem MarshallHall.GeneralGrushko.BinaryLabelling.SymmRunChain.pieceColors_isChain
    {a b : Symmetrify V} (c : SymmRunChain L a b)
      (h : c.colors.IsChain (fun x y : Bool => x ≠ y)) :
    (c.pieces.map (fun r => r.color)).IsChain
      (fun x y : Bool => x ≠ y) := by sorry

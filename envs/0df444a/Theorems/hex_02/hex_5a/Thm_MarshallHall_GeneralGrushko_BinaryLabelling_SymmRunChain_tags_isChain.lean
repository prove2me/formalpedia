-- Prove2me | Theorems.hex_02.hex_5a.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_SymmRunChain_tags_isChain
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.SymmRunChain.tags_isChain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:14:45.009882+00:00
-- url     : https://prove2.me/theorems/025a33fd-fd13-5be5-98aa-8baa5e6703b2
-- title:
--   Symm Run Chain: tags is Chain
-- statement:
--   The Symm Run Chain construction uses the tags is Chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L387-L398
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L387-L398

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

theorem MarshallHall.GeneralGrushko.BinaryLabelling.SymmRunChain.tags_isChain
    {a b : Symmetrify V} (c : SymmRunChain L a b)
    (h : c.colors.IsChain (fun x y : Bool => x ≠ y)) :
    (c.pieces.map L.symmRunTag).IsChain
      (fun x y => binarySumIndex (G := G) (H := H) x ≠
        binarySumIndex (G := G) (H := H) y) := by sorry

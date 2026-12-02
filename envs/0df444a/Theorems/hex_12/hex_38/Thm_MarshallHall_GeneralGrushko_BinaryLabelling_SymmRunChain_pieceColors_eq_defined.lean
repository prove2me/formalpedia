-- Prove2me | Theorems.hex_12.hex_38.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_SymmRunChain_pieceColors_eq_defined
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.SymmRunChain.pieceColors_eq_defined
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:15:54.541074+00:00
-- url     : https://prove2.me/theorems/1238c0d9-cefa-575d-8bd0-363b426485e6
-- title:
--   Symm Run Chain: piece Colors eq defined
-- statement:
--   The Symm Run Chain construction uses the piece Colors eq defined property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L366-L372
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L366-L372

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

theorem MarshallHall.GeneralGrushko.BinaryLabelling.SymmRunChain.pieceColors_eq_defined
    {a b : Symmetrify V} (c : SymmRunChain L a b) :
    c.pieceColors = c.pieces.map (fun r => r.color) := by sorry

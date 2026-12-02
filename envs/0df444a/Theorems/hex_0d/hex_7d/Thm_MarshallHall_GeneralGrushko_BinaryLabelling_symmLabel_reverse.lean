-- Prove2me | Theorems.hex_0d.hex_7d.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmLabel_reverse
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.symmLabel_reverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:14:28.617808+00:00
-- url     : https://prove2.me/theorems/0d7d5b9e-1de8-51f0-822e-ff887319a9f0
-- title:
--   Binary Labelling: symm Label reverse
-- statement:
--   The Binary Labelling construction uses the symm Label reverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L180-L187
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L180-L187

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

theorem MarshallHall.GeneralGrushko.BinaryLabelling.symmLabel_reverse {a b : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b) :
    L.symmLabel (Quiver.reverse e) = factorWordInv (L.symmLabel e) := by sorry

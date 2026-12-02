-- Prove2me | Theorems.hex_48.hex_7b.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathLabels_cast
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.symmPathLabels_cast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:14:23.674293+00:00
-- url     : https://prove2.me/theorems/487b9cd0-7f72-540a-bf39-5648c7f865d2
-- title:
--   Binary Labelling: symm Path Labels cast
-- statement:
--   The Binary Labelling construction uses the symm Path Labels cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L125-L130
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L125-L130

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

theorem MarshallHall.GeneralGrushko.BinaryLabelling.symmPathLabels_cast {a b a' b' : Symmetrify V}
    (ha : a = a') (hb : b = b')
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b) :
    L.symmPathLabels (p.cast ha hb) = L.symmPathLabels p := by sorry

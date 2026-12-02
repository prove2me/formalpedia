-- Prove2me | Theorems.hex_43.hex_90.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_mono_true
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.symmPathRead_mono_true
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:14:38.544179+00:00
-- url     : https://prove2.me/theorems/4390e7a4-2a5a-5537-9230-ac46735fedbc
-- title:
--   Binary Labelling: symm Path Read mono true
-- statement:
--   The Binary Labelling construction uses the symm Path Read mono true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L258-L265
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L258-L265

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

theorem MarshallHall.GeneralGrushko.BinaryLabelling.symmPathRead_mono_true {a b : Symmetrify V}
    {p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b}
    (hp : L.symmIsMonochromatic p true) :
    ∃ h : H, L.symmPathRead p = Monoid.Coprod.inr h := by sorry

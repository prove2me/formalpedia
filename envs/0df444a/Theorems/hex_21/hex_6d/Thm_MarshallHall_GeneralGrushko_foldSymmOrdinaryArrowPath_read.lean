-- Prove2me | Theorems.hex_21.hex_6d.Thm_MarshallHall_GeneralGrushko_foldSymmOrdinaryArrowPath_read
-- name    : MarshallHall.GeneralGrushko.foldSymmOrdinaryArrowPath_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:17:49.450577+00:00
-- url     : https://prove2.me/theorems/216d7d69-8566-5d1e-b7cb-096044f38c01
-- title:
--   General Grushko: fold Symm Ordinary Arrow Path read
-- statement:
--   The General Grushko construction uses the fold Symm Ordinary Arrow Path read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1057-L1080
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1057-L1080

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {V : Type u} [Fintype V]
variable {G H : Type v} [Group G] [Group H]
  [qV : Quiver V] [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.foldSymmOrdinaryArrowPath_read {a b : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    {x y : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y)
    (he₀ : symmAllArrow e ≠ e₀)
    (her : symmAllArrow e ≠ allArrowReverse e₀) :
    (@BinaryLabelling.pathRead G H (foldVertex a b)
      _ _ (foldQuiver e₀) (foldHasReverse e₀)
      (foldLabelling L e₀) _ _
      (foldSymmOrdinaryArrowPath e₀ e he₀ her)) =
      separatedMap (L.symmLabel e) := by sorry

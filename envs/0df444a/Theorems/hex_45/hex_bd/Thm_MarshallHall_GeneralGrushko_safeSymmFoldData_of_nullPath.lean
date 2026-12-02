-- Prove2me | Theorems.hex_45.hex_bd.Thm_MarshallHall_GeneralGrushko_safeSymmFoldData_of_nullPath
-- name    : MarshallHall.GeneralGrushko.safeSymmFoldData_of_nullPath
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:18:43.432976+00:00
-- url     : https://prove2.me/theorems/45bd41a8-d044-5cd1-9da0-8ff094067552
-- title:
--   General Grushko: safe Symm Fold Data of null Path
-- statement:
--   The General Grushko construction uses the safe Symm Fold Data of null Path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1741-L1773
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1741-L1773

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

theorem MarshallHall.GeneralGrushko.safeSymmFoldData_of_nullPath
    {a b : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a b)
    (hp : L.symmPathRead p = 1)
    (hdecomp : ∃ c : Symmetrify V,
      ∃ e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a c,
        ∃ q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) c b,
          p = e.toPath.comp q ∧
            foldSymmPathAvoid (symmOrientedArrow e) q) :
    ∃ c : Symmetrify V,
      ∃ e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a c,
        ∃ q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) c b,
          p = e.toPath.comp q ∧
            foldSymmPathAvoid (symmOrientedArrow e) q ∧
            L.symmPathRead q =
              (separatedMap
                (allArrowLabel L (symmOrientedArrow e)))⁻¹ := by sorry

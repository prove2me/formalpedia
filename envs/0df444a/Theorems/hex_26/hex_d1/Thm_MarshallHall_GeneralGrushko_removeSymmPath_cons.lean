-- Prove2me | Theorems.hex_26.hex_d1.Thm_MarshallHall_GeneralGrushko_removeSymmPath_cons
-- name    : MarshallHall.GeneralGrushko.removeSymmPath_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:23:45.024324+00:00
-- url     : https://prove2.me/theorems/26d151f2-0b77-51f2-9fd1-1f5c4dfa3f3f
-- title:
--   General Grushko: remove Symm Path cons
-- statement:
--   The General Grushko construction uses the remove Symm Path cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L926-L939
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L926-L939

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.removeSymmPath_cons {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v)
    {x y z : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V)
      (@Quiver.symmetrifyQuiver V qV) x y)
    (e : @Quiver.Hom (Symmetrify V)
      (@Quiver.symmetrifyQuiver V qV) y z) :
    removeSymmPath e₀ ha hn (Path.cons p e) =
      @Quiver.Path.comp (Symmetrify (RemovedVertex v))
        (@Quiver.symmetrifyQuiver (RemovedVertex v)
          (removeQuiver e₀ ha hn)) _ _ _
        (removeSymmPath e₀ ha hn p)
        (removeSymmEdgePath e₀ ha hn e) := by sorry

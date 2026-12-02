-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.removeReverseFree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:28:29.981228+00:00
-- url     : https://prove2.me/submissions/eb3f9c47-d15c-4a25-b005-6138dfb6ecbf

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
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v)
    (hfree : ReverseFree (V := V)) :
    letI : Fintype (RemovedVertex v) := removedVertexFintype v
    letI : Quiver (RemovedVertex v) := removeQuiver e₀ ha hn
    letI : HasInvolutiveReverse (RemovedVertex v) :=
      removeHasReverse e₀ ha hn
    letI (x y : RemovedVertex v) :
        Fintype (@Quiver.Hom (RemovedVertex v)
          (removeQuiver e₀ ha hn) x y) :=
      removeQuiverHomFintype e₀ ha hn x y
    ReverseFree (V := RemovedVertex v) := by
  letI : Fintype (RemovedVertex v) := removedVertexFintype v
  letI : Quiver (RemovedVertex v) := removeQuiver e₀ ha hn
  letI : HasInvolutiveReverse (RemovedVertex v) :=
    removeHasReverse e₀ ha hn
  letI (x y : RemovedVertex v) :
      Fintype (@Quiver.Hom (RemovedVertex v)
        (removeQuiver e₀ ha hn) x y) :=
    removeQuiverHomFintype e₀ ha hn x y
  intro e h
  apply hfree e.2.2.1.1
  have h' := congrArg
    (fun z : @AllArrow (RemovedVertex v) (removeQuiver e₀ ha hn) =>
      z.2.2.1.1) h
  change allArrowReverse (e.2.2.1.1) = e.2.2.1.1 at h'
  exact h'
end MarshallHall.GeneralGrushko

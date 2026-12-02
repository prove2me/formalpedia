-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.foldedMarkedGraphSymm_weaklyConnected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:20:24.677927+00:00
-- url     : https://prove2.me/submissions/0c3d9089-335c-4cfd-89cf-2ebec15d42df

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
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {a b : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = a)
    (q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV)
      ((@Quiver.Symmetrify.of V qV).obj (allArrowTarget e₀))
      ((@Quiver.Symmetrify.of V qV).obj b))
    (hq : foldSymmPathAvoid e₀ q)
    (hM : M.WeaklyConnected) :
    @MarkedBinaryGraph.WeaklyConnected n G H (foldVertex a b) _ _
      (foldQuiver e₀) (foldHasReverse e₀)
      (foldedMarkedGraphSymm M e₀ ha q hq) := by
  intro v
  refine Quotient.inductionOn v ?_
  intro v
  obtain ⟨p⟩ := hM v
  let r := foldSymmMapPath e₀ ha q hq p
  exact ⟨@Prefunctor.mapPath (foldVertex a b) (foldQuiver e₀)
    (Symmetrify (foldVertex a b))
    (@Quiver.symmetrifyQuiver (foldVertex a b) (foldQuiver e₀))
    (@Quiver.Symmetrify.of (foldVertex a b) (foldQuiver e₀)) _ _ r⟩
end MarshallHall.GeneralGrushko

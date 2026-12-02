-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.removedMarkedGraph_euler_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:29:33.09961+00:00
-- url     : https://prove2.me/submissions/43b34bee-909b-4d98-8c66-d469df5ad02f

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
import Theorems.hex_85.hex_0a.Thm_MarshallHall_GeneralGrushko_removeAllArrow_card_eq_removedEdge_card
import Theorems.hex_11.hex_56.Thm_MarshallHall_GeneralGrushko_removedVertex_card_add_one
import Theorems.hex_c3.hex_d7.Thm_MarshallHall_GeneralGrushko_deletedEdge_card_add_two_eq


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
theorem _root_.solution {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {v : V} (hbase : M.base ≠ v)
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (hfree : ReverseFree (V := V))
    (hEuler : Fintype.card (AllArrow (V := V)) ≤
      2 * (n + Fintype.card V - 1)) :
    letI : Fintype (RemovedVertex v) := removedVertexFintype v
    letI : Quiver (RemovedVertex v) := removeQuiver e₀ ha hn
    letI : HasInvolutiveReverse (RemovedVertex v) :=
      removeHasReverse e₀ ha hn
    letI (x y : RemovedVertex v) :
        Fintype (@Quiver.Hom (RemovedVertex v)
          (removeQuiver e₀ ha hn) x y) :=
      removeQuiverHomFintype e₀ ha hn x y
    Fintype.card (@AllArrow (RemovedVertex v) (removeQuiver e₀ ha hn)) ≤
      2 * (n + Fintype.card (RemovedVertex v) - 1) := by
  letI : Fintype (RemovedVertex v) := removedVertexFintype v
  letI : Quiver (RemovedVertex v) := removeQuiver e₀ ha hn
  letI : HasInvolutiveReverse (RemovedVertex v) :=
    removeHasReverse e₀ ha hn
  letI (x y : RemovedVertex v) :
      Fintype (@Quiver.Hom (RemovedVertex v)
        (removeQuiver e₀ ha hn) x y) :=
    removeQuiverHomFintype e₀ ha hn x y
  have hcard := removeAllArrow_card_eq_removedEdge_card e₀ ha hn
  have hdel := deletedEdge_card_add_two_eq
    (AllArrow (V := V)) e₀ (allArrowReverse e₀) (hfree e₀).symm
  have hcard' :
      Fintype.card (@AllArrow (RemovedVertex v) (removeQuiver e₀ ha hn)) + 2 =
        Fintype.card (AllArrow (V := V)) := by
    rw [hcard]
    exact hdel
  have hvertex := removedVertex_card_add_one v
  omega
end MarshallHall.GeneralGrushko

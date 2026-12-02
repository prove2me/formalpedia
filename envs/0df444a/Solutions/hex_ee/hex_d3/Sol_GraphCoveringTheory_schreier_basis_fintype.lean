-- Prove2me | solution 1 for GraphCoveringTheory.schreier_basis_fintype
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:07:24.693897+00:00
-- url     : https://prove2.me/submissions/e26e74a8-7d5a-4988-ae20-cc82cac43947

import Definitions.hex_d3.hex_fd.Def_GraphCoveringTheory_SchreierCover
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.Tactic
import Definitions.hex_db.hex_51.Def_GraphCoveringTheory_IndexFormula
import Theorems.hex_2d.hex_92.Thm_GraphCoveringTheory_freeGroupoid_end_free_basis

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open GraphCoveringTheory
namespace GraphCoveringTheory
theorem _root_.solution (α : Type u) [Fintype α]
    (H : Subgroup (FreeGroup α)) [H.FiniteIndex] :
    Nonempty (FreeGroupBasis
      (Fin (H.index * Fintype.card α + 1 - H.index)) H) := by
  letI : Fintype (FreeGroup α ⧸ H) := H.fintypeQuotientOfFiniteIndex
  letI : Nonempty (FreeGroup α ⧸ H) :=
    ⟨((1 : FreeGroup α) : FreeGroup α ⧸ H)⟩
  letI : MulAction.IsPretransitive (FreeGroup α) (FreeGroup α ⧸ H) :=
    MulAction.isPretransitive_quotient (FreeGroup α) H
  letI : IsConnected
      (ActionCategory (FreeGroup α) (FreeGroup α ⧸ H)) :=
    zigzag_isConnected fun x y =>
      Relation.ReflTransGen.single <|
        Or.inl <| nonempty_subtype.mpr
          (show _ from MulAction.exists_smul_eq (FreeGroup α) x.back y.back)
  letI : IsFreeGroupoid
      (ActionCategory (FreeGroup α) (FreeGroup α ⧸ H)) :=
    freeActionGroupoidIsFree α (FreeGroup α ⧸ H)
  letI : Fintype (ActionCategory (FreeGroup α) (FreeGroup α ⧸ H)) :=
    actionCategoryFintype (FreeGroup α) (FreeGroup α ⧸ H)
  letI : Fintype
      (IsFreeGroupoid.Generators
        (ActionCategory (FreeGroup α) (FreeGroup α ⧸ H))) :=
    Fintype.ofEquiv (FreeGroup α ⧸ H)
      (ActionCategory.objEquiv (FreeGroup α) (FreeGroup α ⧸ H))
  letI : ∀ a b : IsFreeGroupoid.Generators
      (ActionCategory (FreeGroup α) (FreeGroup α ⧸ H)), Fintype (a ⟶ b) :=
    fun a b => coverHomFintype α (FreeGroup α ⧸ H) a b
  letI : Fintype (Quiver.Total (CoverVertex α (FreeGroup α ⧸ H))) :=
    FiniteGraphFreeGroup.baseTotalFintype
  letI : Fintype
      (@Quiver.Total (CoverVertex α (FreeGroup α ⧸ H))
        (freeActionGroupoidIsFree α (FreeGroup α ⧸ H)).quiverGenerators) :=
    Fintype.ofEquiv
      ((FreeGroup α ⧸ H) × α)
      (freeActionGeneratorTotalEquiv α (FreeGroup α ⧸ H)).symm
  letI : Fintype
      (Quiver.Total
        (IsFreeGroupoid.Generators
          (ActionCategory (FreeGroup α) (FreeGroup α ⧸ H)))) :=
    FiniteGraphFreeGroup.baseTotalFintype
  let r : ActionCategory (FreeGroup α) (FreeGroup α ⧸ H) :=
    ActionCategory.objEquiv (FreeGroup α) (FreeGroup α ⧸ H)
      ((1 : FreeGroup α) : FreeGroup α ⧸ H)
  have hconn : IsConnected
      (ActionCategory (FreeGroup α) (FreeGroup α ⧸ H)) := inferInstance
  have h := @freeGroupoid_end_free_basis
    (ActionCategory (FreeGroup α) (FreeGroup α ⧸ H))
    (by infer_instance)
    (freeActionGroupoidIsFree α (FreeGroup α ⧸ H))
    hconn
    (by infer_instance)
    (by exact fun a b => coverHomFintype α (FreeGroup α ⧸ H) a b)
    r
  have hvertices : Fintype.card
      (IsFreeGroupoid.Generators
      (ActionCategory (FreeGroup α) (FreeGroup α ⧸ H))) = H.index := by
    change Fintype.card (ActionCategory (FreeGroup α) (FreeGroup α ⧸ H)) = H.index
    calc
      Fintype.card (ActionCategory (FreeGroup α) (FreeGroup α ⧸ H)) =
          Fintype.card (FreeGroup α ⧸ H) :=
        Fintype.card_congr (ActionCategory.objEquiv
          (FreeGroup α) (FreeGroup α ⧸ H)).symm
      _ = Nat.card (FreeGroup α ⧸ H) := Nat.card_eq_fintype_card.symm
      _ = H.index := (Subgroup.index_eq_card H).symm
  have hquotient : Fintype.card (FreeGroup α ⧸ H) = H.index := by
    calc
      Fintype.card (FreeGroup α ⧸ H) =
          Nat.card (FreeGroup α ⧸ H) := Nat.card_eq_fintype_card.symm
      _ = H.index := (Subgroup.index_eq_card H).symm
  have hedges : Fintype.card
      (Quiver.Total
        (IsFreeGroupoid.Generators
          (ActionCategory (FreeGroup α) (FreeGroup α ⧸ H)))) =
      H.index * Fintype.card α := by
    have htotal : Fintype.card
        (Quiver.Total
          (IsFreeGroupoid.Generators
            (ActionCategory (FreeGroup α) (FreeGroup α ⧸ H)))) =
        Fintype.card ((FreeGroup α ⧸ H) × α) :=
      Fintype.card_congr (freeActionGeneratorTotalEquiv α
        (FreeGroup α ⧸ H))
    rw [htotal]
    simp only [Fintype.card_prod]
    simp [hquotient]
  rcases h with ⟨B⟩
  have e' : End r ≃* H := by
    simpa [r] using (ActionCategory.endMulEquivSubgroup H)
  have hdim :
      Fintype.card (Quiver.Total
          (IsFreeGroupoid.Generators
            (ActionCategory (FreeGroup α) (FreeGroup α ⧸ H)))) + 1 -
          Fintype.card (IsFreeGroupoid.Generators
            (ActionCategory (FreeGroup α) (FreeGroup α ⧸ H))) =
        H.index * Fintype.card α + 1 - H.index := by
    rw [hedges, hvertices]
  rw [hdim] at B
  exact ⟨B.map e'⟩
end GraphCoveringTheory

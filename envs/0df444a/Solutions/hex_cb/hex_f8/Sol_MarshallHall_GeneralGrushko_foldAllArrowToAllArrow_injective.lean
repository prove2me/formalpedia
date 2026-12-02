-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.foldAllArrowToAllArrow_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:17:59.012578+00:00
-- url     : https://prove2.me/submissions/36412165-0e55-41a8-bcf3-8f9de64602ca

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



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
theorem _root_.solution {a b : V}
    (e₀ : AllArrow (V := V)) :
    Function.Injective (foldAllArrowToAllArrow (a := a) (b := b) e₀) := by
  intro e₁ e₂ h
  have hd : e₁.2.2.1 = e₂.2.2.1 := by
    apply Subtype.ext
    exact h
  have hx : e₁.1 = e₂.1 := by
    calc
      e₁.1 = foldEdgeSource e₀ e₁.2.2.1 := e₁.2.2.2.1.symm
      _ = foldEdgeSource e₀ e₂.2.2.1 := congrArg (foldEdgeSource e₀) hd
      _ = e₂.1 := e₂.2.2.2.1
  have hy : e₁.2.1 = e₂.2.1 := by
    calc
      e₁.2.1 = foldEdgeTarget e₀ e₁.2.2.1 := e₁.2.2.2.2.symm
      _ = foldEdgeTarget e₀ e₂.2.2.1 := congrArg (foldEdgeTarget e₀) hd
      _ = e₂.2.1 := e₂.2.2.2.2
  cases e₁ with
  | mk x₁ be₁ =>
    cases be₁ with
    | mk y₁ f₁ =>
      cases e₂ with
      | mk x₂ be₂ =>
        cases be₂ with
        | mk y₂ f₂ =>
          simp only at hx hy
          subst x₂
          subst y₂
          have hf : f₁ = f₂ := by
            apply Subtype.ext
            exact hd
          cases hf
          rfl
end MarshallHall.GeneralGrushko

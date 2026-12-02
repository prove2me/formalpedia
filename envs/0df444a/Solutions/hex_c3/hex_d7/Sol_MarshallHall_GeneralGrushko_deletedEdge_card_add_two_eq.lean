-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.deletedEdge_card_add_two_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:18:56.699382+00:00
-- url     : https://prove2.me/submissions/6b098676-75f3-42e9-8c26-396a35214d07

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Theorems.hex_b1.hex_2f.Thm_MarshallHall_GeneralGrushko_deletedEdge_card_add_two_le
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
namespace MarshallHall.GeneralGrushko
theorem _root_.solution (E : Type v) [Fintype E]
    (e₀ e₀' : E) (hne : e₀ ≠ e₀') :
    Fintype.card (deletedEdge E e₀ e₀') + 2 = Fintype.card E := by
  classical
  let f : deletedEdge E e₀ e₀' ⊕ Fin 2 → E := fun x =>
    match x with
    | Sum.inl e => e.1
    | Sum.inr i => if i = 0 then e₀ else e₀'
  have hsurj : Function.Surjective f := by
    intro z
    by_cases hz₀ : z = e₀
    · exact ⟨Sum.inr 0, by simp [f, hz₀]
      ⟩
    by_cases hz₁ : z = e₀'
    · exact ⟨Sum.inr 1, by simp [f, hz₁]
      ⟩
    · exact ⟨Sum.inl ⟨z, hz₀, hz₁⟩, by simp [f, hz₀, hz₁]
      ⟩
  have hc : Fintype.card E ≤
      Fintype.card (deletedEdge E e₀ e₀' ⊕ Fin 2) :=
    Fintype.card_le_of_surjective f hsurj
  have hc' : Fintype.card E ≤ Fintype.card (deletedEdge E e₀ e₀') + 2 := by
    simpa [Fintype.card_sum, Fintype.card_fin] using hc
  have hle : Fintype.card (deletedEdge E e₀ e₀') + 2 ≤
      Fintype.card E := deletedEdge_card_add_two_le E e₀ e₀' hne
  exact Nat.le_antisymm hle hc'
end MarshallHall.GeneralGrushko

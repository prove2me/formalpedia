-- Prove2me | solution 1 for MarshallHall.rank_freeGroup_finite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:55:29.588968+00:00
-- url     : https://prove2.me/submissions/c1ecf34e-2148-4d8a-a005-b100b11dc379

import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_of

set_option autoImplicit true
universe u
noncomputable section
open Monoid.Coprod
open MarshallHall
namespace MarshallHall
theorem _root_.solution (α : Type u) [Fintype α] :
    Group.rank (FreeGroup α) = Fintype.card α := by
  classical
  let S₀ : Finset (FreeGroup α) := Finset.univ.image FreeGroup.of
  have hS₀ : Subgroup.closure (S₀ : Set (FreeGroup α)) = ⊤ := by
    rw [Finset.coe_image]
    simpa using (FreeGroup.closure_range_of α)
  have hup : Group.rank (FreeGroup α) ≤ Fintype.card α := by
    apply (Group.rank_le hS₀).trans_eq
    rw [show S₀.card = (Finset.univ : Finset α).card by
      simp [S₀, Finset.card_image_of_injective _ FreeGroup.of_injective]]
    simp
  obtain ⟨S, hcard, hS⟩ := Group.rank_spec (FreeGroup α)
  let T : Finset (FreeAbelianGroup α) := S.image abelianizedValue
  have hspan : Submodule.span ℤ (T : Set (FreeAbelianGroup α)) = ⊤ := by
    apply top_unique
    intro x hx
    clear hx
    induction x using FreeAbelianGroup.induction_on with
    | zero =>
        rw [← abelianizedValue_one]
        exact (Submodule.span ℤ (T : Set (FreeAbelianGroup α))).zero_mem
    | of a =>
        have ha : FreeGroup.of a ∈ Subgroup.closure (S : Set (FreeGroup α)) := by
          rw [hS]
          trivial
        have hp : abelianizedValue (FreeGroup.of a) ∈
            Submodule.span ℤ (T : Set (FreeAbelianGroup α)) := by
          refine Subgroup.closure_induction (p := fun y _ =>
            abelianizedValue y ∈ Submodule.span ℤ (T : Set (FreeAbelianGroup α))) ?_ ?_ ?_ ?_ ha
          · intro y hy
            exact Submodule.subset_span (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
          · rw [abelianizedValue_one]
            exact (Submodule.span ℤ (T : Set (FreeAbelianGroup α))).zero_mem
          · intro y z _ _ hy hz
            rw [abelianizedValue_mul]
            exact (Submodule.span ℤ (T : Set (FreeAbelianGroup α))).add_mem hy hz
          · intro y _ hy
            rw [abelianizedValue_inv]
            exact (Submodule.span ℤ (T : Set (FreeAbelianGroup α))).neg_mem hy
        simpa only [abelianizedValue_of] using hp
    | neg x ih =>
        exact (Submodule.span ℤ (T : Set (FreeAbelianGroup α))).neg_mem ih
    | add x y ihx ihy =>
        exact (Submodule.span ℤ (T : Set (FreeAbelianGroup α))).add_mem ihx ihy
  have hlow : Fintype.card α ≤ S.card := by
    have hfin := finrank_span_finset_le_card (R := ℤ)
      (M := FreeAbelianGroup α) T
    have hfin' : Module.finrank ℤ (FreeAbelianGroup α) ≤ T.card := by
      change Module.finrank ℤ (Submodule.span ℤ (T : Set (FreeAbelianGroup α))) ≤ T.card at hfin
      rw [hspan] at hfin
      simpa only [finrank_top] using hfin
    rw [Module.finrank_eq_card_basis (FreeAbelianGroup.basis α)] at hfin'
    have hT : T.card ≤ S.card := by
      simpa only [T] using
        (Finset.card_image_le : (S.image abelianizedValue).card ≤ S.card)
    exact hfin'.trans hT
  exact le_antisymm hup (by simpa [hcard] using hlow)
end MarshallHall

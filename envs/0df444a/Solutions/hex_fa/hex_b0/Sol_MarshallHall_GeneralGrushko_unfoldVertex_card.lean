-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldVertex_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:26:22.086127+00:00
-- url     : https://prove2.me/submissions/9bf14e13-53f1-4121-baac-fb68e6dc18aa

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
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
variable {G H : Type v} [Group G] [Group H]
  {V : Type u} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution (a : V) :
    Fintype.card (UnfoldVertex a) = Fintype.card V + 1 := by
  classical
  have hcomp := Fintype.card_subtype_compl (fun x : V => x = a)
  have heq : Fintype.card {x : V // x = a} = 1 := by
    simpa using Fintype.card_subtype_eq a
  have hpos : 1 ≤ Fintype.card V := by
    exact Fintype.card_pos_iff.mpr ⟨a⟩
  change Fintype.card ({x : V // x ≠ a} ⊕ Bool) =
    Fintype.card V + 1
  rw [Fintype.card_sum, Fintype.card_bool, hcomp, heq]
  omega
end MarshallHall.GeneralGrushko

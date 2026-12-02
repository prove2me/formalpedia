-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.factorMul_assoc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:32:18.951835+00:00
-- url     : https://prove2.me/submissions/545fbffe-e787-4330-8bfa-a459b81b6da4

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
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
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution (x y z : Sum G H)
    (hxy : binarySumIndex (G := G) (H := H) x =
      binarySumIndex (G := G) (H := H) y)
    (hyz : binarySumIndex (G := G) (H := H) y =
      binarySumIndex (G := G) (H := H) z)
    (hleft : binarySumIndex (G := G) (H := H) (factorMul x y) =
      binarySumIndex (G := G) (H := H) z)
    (hright : binarySumIndex (G := G) (H := H) x =
      binarySumIndex (G := G) (H := H) (factorMul y z)) :
    factorMul (factorMul x y) z =
      factorMul x (factorMul y z) := by
  cases x with
  | inl x =>
      cases y with
      | inl y =>
          cases z with
          | inl z => simp [factorMul, mul_assoc]
          | inr z => cases hyz
      | inr y => cases hxy
  | inr x =>
      cases y with
      | inl y => cases hxy
      | inr y =>
          cases z with
          | inl z => cases hyz
          | inr z => simp [factorMul, mul_assoc]
end MarshallHall.GeneralGrushko

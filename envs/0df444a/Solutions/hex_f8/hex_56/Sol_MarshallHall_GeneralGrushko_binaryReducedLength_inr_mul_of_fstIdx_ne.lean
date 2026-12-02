-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.binaryReducedLength_inr_mul_of_fstIdx_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:17:07.641578+00:00
-- url     : https://prove2.me/submissions/79a0238a-63c9-4d7c-b67d-6e9b5cfc8973

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_71.hex_d5.Thm_MarshallHall_GeneralGrushko_binaryReducedWord_inr_mul_of_fstIdx_ne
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
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution (h : H) (x : G ∗ H)
    (hidx : (binaryReducedWord (G := G) (H := H) x).fstIdx ≠ some true)
    (hh : h ≠ 1) :
    binaryReducedLength (G := G) (H := H) (inr h * x) =
      binaryReducedLength x + 1 := by
  rw [binaryReducedLength,
    binaryReducedWord_inr_mul_of_fstIdx_ne (G := G) (H := H) h x hidx hh]
  simp [Monoid.CoprodI.Word.cons, binaryReducedLength]
end MarshallHall.GeneralGrushko

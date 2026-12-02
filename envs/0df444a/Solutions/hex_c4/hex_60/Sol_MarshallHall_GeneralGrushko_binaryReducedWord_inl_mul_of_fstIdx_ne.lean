-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.binaryReducedWord_inl_mul_of_fstIdx_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:11:32.58366+00:00
-- url     : https://prove2.me/submissions/71e1cc64-9513-464a-8226-d359528e5fcd

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_80.hex_76.Thm_MarshallHall_GeneralGrushko_binaryReducedWord_prod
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
theorem _root_.solution (g : G) (x : G ∗ H)
    (hidx : (binaryReducedWord (G := G) (H := H) x).fstIdx ≠ some false)
    (hg : g ≠ 1) :
    binaryReducedWord (G := G) (H := H) (inl g * x) =
      Monoid.CoprodI.Word.cons g (binaryReducedWord x) hidx hg := by
  apply (Monoid.CoprodI.Word.equiv (M := binaryFamily G H)).symm.injective
  change Monoid.CoprodI.Word.prod
      (binaryReducedWord (G := G) (H := H) (inl g * x)) =
    Monoid.CoprodI.Word.prod
      (Monoid.CoprodI.Word.cons g (binaryReducedWord x) hidx hg)
  rw [binaryReducedWord_prod]
  erw [Monoid.CoprodI.Word.prod_cons]
  rw [binaryReducedWord_prod]
  change binaryToIndexed (G := G) (H := H) (inl g * x) =
    Monoid.CoprodI.of (M := binaryFamily G H) (i := false) g *
      binaryToIndexed (G := G) (H := H) x
  simp [binaryToIndexed, indexedLeft]
  rfl
end MarshallHall.GeneralGrushko

-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.factorWordProd_binaryReducedLetters
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:11:37.498163+00:00
-- url     : https://prove2.me/submissions/37328745-f139-4264-958c-bf6e12ec0510

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_80.hex_76.Thm_MarshallHall_GeneralGrushko_binaryReducedWord_prod
import Theorems.hex_3c.hex_29.Thm_MarshallHall_GeneralGrushko_binaryToIndexed_factorWordProd
import Theorems.hex_64.hex_cb.Thm_MarshallHall_GeneralGrushko_binaryLetterToIndexed_map_prod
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
theorem _root_.solution (x : G ∗ H) :
    factorWordProd (binaryReducedLetters (G := G) (H := H) x) = x := by
  classical
  apply (binaryIndexedEquiv (G := G) (H := H)).injective
  calc
    binaryToIndexed (G := G) (H := H)
        (factorWordProd (binaryReducedLetters (G := G) (H := H) x)) =
        ((binaryReducedLetters (G := G) (H := H) x).map
          (binaryLetterToIndexed (G := G) (H := H))).prod :=
      binaryToIndexed_factorWordProd _
    _ = ((binaryReducedWord (G := G) (H := H) x).toList.map
          (fun z => Monoid.CoprodI.of z.2)).prod := by
      simpa [binaryReducedLetters, List.map_map] using
        (binaryLetterToIndexed_map_prod (G := G) (H := H)
          ((binaryReducedWord (G := G) (H := H) x).toList))
    _ = Monoid.CoprodI.Word.prod (binaryReducedWord (G := G) (H := H) x) := rfl
    _ = binaryToIndexed (G := G) (H := H) x :=
      binaryReducedWord_prod (G := G) (H := H) x
end MarshallHall.GeneralGrushko

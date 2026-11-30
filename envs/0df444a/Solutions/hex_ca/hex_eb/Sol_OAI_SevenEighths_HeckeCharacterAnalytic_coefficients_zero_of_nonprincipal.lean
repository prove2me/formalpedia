-- Prove2me | solution 1 for OAI.SevenEighths.HeckeCharacterAnalytic.coefficients_zero_of_nonprincipal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T22:46:15.422451+00:00
-- url     : https://prove2.me/submissions/72ed7680-159f-4190-b714-762c02a3cf37

import Definitions.hex_d5.hex_25.Def_OAI_NumberTheory_DirichletL_Hecke_Coordinates
import Definitions.hex_c4.hex_ed.Def_OAI_NumberTheory_DirichletL_Hecke_CharacterAnalytic
import Theorems.hex_bf.hex_95.Thm_OAI_SevenEighths_HeckeCharacterAnalytic_residue_zero_of_nonprincipal
import Theorems.hex_4b.hex_48.Thm_OAI_SevenEighths_EisensteinTheta_parityPair_k
import Theorems.hex_61.hex_2b.Thm_OAI_SevenEighths_HeckeCoordinates_coordinateQuotientHom_intCast
import Theorems.hex_55.hex_c2.Thm_OAI_SevenEighths_HeckeFamily_elementCoeff_one
import Theorems.hex_72.hex_63.Thm_OAI_SevenEighths_HeckeTheta_pair_k
import Theorems.hex_02.hex_6f.Thm_OAI_SevenEighths_ThetaProduct_rectangularPair_k
attribute [local simp] OAI.SevenEighths.EisensteinTheta.parityPair_k
attribute [local simp] OAI.SevenEighths.HeckeCoordinates.coordinateQuotientHom_intCast
attribute [local simp] OAI.SevenEighths.HeckeFamily.elementCoeff_one
attribute [local simp] OAI.SevenEighths.HeckeTheta.pair_k
attribute [local simp] OAI.SevenEighths.ThetaProduct.rectangularPair_k



set_option autoImplicit false
open OAI
noncomputable section
open scoped BigOperators
open OAI.SevenEighths OAI.SevenEighths.HeckeCharacterAnalytic
namespace OAI.SevenEighths.HeckeCharacterAnalytic
theorem _root_.solution (χ : HeckeFamily.Character) (hχ : χ.residue ≠ 1) :
    HeckeFamily.coefficients χ (0, 0) = 0 := by
  simpa only [HeckeFamily.coefficients, HeckeFamily.elementCoeff,
    HeckeFamily.coordinateElement, Fin.val_zero, Int.natCast_zero, Int.cast_zero,
    zero_mul, zero_add, map_zero] using residue_zero_of_nonprincipal χ hχ
end OAI.SevenEighths.HeckeCharacterAnalytic

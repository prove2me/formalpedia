-- Prove2me | Theorems.hex_31.hex_f5.Thm_OAI_SevenEighths_HeckeFamily_elementCoeff_power_of_unit
-- name    : OAI.SevenEighths.HeckeFamily.elementCoeff_power_of_unit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T22:48:12.811937+00:00
-- url     : https://prove2.me/theorems/31f53bfd-83a0-4a9d-99ff-88689c24d12b
-- title:
--   Hecke Family: element Coeff power of unit
-- statement:
--   The Hecke Family construction uses the element Coeff power of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Hecke/Operations.lean#L46-L52
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Hecke/Operations.lean#L46-L52

import Definitions.hex_e8.hex_0b.Def_OAI_NumberTheory_DirichletL_Hecke_Family
import Definitions.hex_23.hex_3a.Def_OAI_NumberTheory_DirichletL_ResidueCharacter
import Definitions.hex_cb.hex_0e.Def_OAI_NumberTheory_DirichletL_Hecke_Operations
set_option autoImplicit false
open OAI
noncomputable section
open OAI.SevenEighths OAI.SevenEighths.HeckeFamily

theorem OAI.SevenEighths.HeckeFamily.elementCoeff_power_of_unit (χ : Character) (n : ℕ) (z : O)
    (hz : IsUnit (Ideal.Quotient.mk χ.modulus z)) :
    elementCoeff (χ.power n) z = elementCoeff χ z ^ n := by sorry

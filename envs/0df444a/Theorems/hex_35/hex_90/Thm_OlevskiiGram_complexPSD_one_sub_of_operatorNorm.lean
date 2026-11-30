-- Prove2me | Theorems.hex_35.hex_90.Thm_OlevskiiGram_complexPSD_one_sub_of_operatorNorm
-- name    : OlevskiiGram.complexPSD_one_sub_of_operatorNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:31:55.810132+00:00
-- url     : https://prove2.me/theorems/35905d98-3165-5b81-8b6f-8653d4cd9413
-- title:
--   Olevskii Gram: complex PSD one sub of operator Norm
-- statement:
--   The Olevskii Gram construction uses the complex PSD one sub of operator Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ComplexReduction.lean#L81-L100
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ComplexReduction.lean#L81-L100

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Definitions.hex_df.hex_83.Def_Lean_Code_ComplexReduction
set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open OlevskiiGram

theorem OlevskiiGram.complexPSD_one_sub_of_operatorNorm
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    matrixL2OperatorNormLE A 1 → ComplexPSD (1 - A) := by sorry

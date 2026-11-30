-- Prove2me | Theorems.hex_36.hex_57.Thm_OlevskiiGram_complexPSD_of_posSemidef
-- name    : OlevskiiGram.complexPSD_of_posSemidef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:31:46.791406+00:00
-- url     : https://prove2.me/theorems/3657173e-a113-5f82-bbe5-cb0bd723b0a4
-- title:
--   Olevskii Gram: complex PSD of pos Semidef
-- statement:
--   Bridge from Mathlib's complex matrix PSD predicate to the scaffold predicate.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ComplexReduction.lean#L58-L64
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ComplexReduction.lean#L58-L64

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Definitions.hex_df.hex_83.Def_Lean_Code_ComplexReduction
set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open OlevskiiGram

theorem OlevskiiGram.complexPSD_of_posSemidef
    {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    A.PosSemidef → ComplexPSD A := by sorry

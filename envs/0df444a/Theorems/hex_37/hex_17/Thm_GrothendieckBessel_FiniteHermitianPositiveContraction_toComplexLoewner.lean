-- Prove2me | Theorems.hex_37.hex_17.Thm_GrothendieckBessel_FiniteHermitianPositiveContraction_toComplexLoewner
-- name    : GrothendieckBessel.FiniteHermitianPositiveContraction.toComplexLoewner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:37:29.251377+00:00
-- url     : https://prove2.me/theorems/37178b1f-39a3-5e1f-b0cd-28cbf0b0c897
-- title:
--   Finite Hermitian Positive Contraction: to Complex Loewner
-- statement:
--   The finite-sum positive-contraction condition implies matrix Loewner bounds.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/FiniteBlackBox.lean#L61-L79
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/FiniteBlackBox.lean#L61-L79

import Definitions.hex_f9.hex_b1.Def_Lean_Code_Conventions
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Definitions.hex_df.hex_83.Def_Lean_Code_ComplexReduction
import Definitions.hex_d9.hex_cc.Def_Lean_Code_StepFunctions
import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
open GrothendieckBessel

theorem GrothendieckBessel.FiniteHermitianPositiveContraction.toComplexLoewner
    {F : Type*} [Fintype F] [DecidableEq F]
    {h : F → F → ℂ} (hh : FiniteHermitianPositiveContraction h) :
    OlevskiiGram.ComplexLoewnerBetweenZeroAndOne h := by sorry

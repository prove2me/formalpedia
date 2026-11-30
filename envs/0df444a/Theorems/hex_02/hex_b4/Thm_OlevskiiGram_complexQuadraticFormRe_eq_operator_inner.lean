-- Prove2me | Theorems.hex_02.hex_b4.Thm_OlevskiiGram_complexQuadraticFormRe_eq_operator_inner
-- name    : OlevskiiGram.complexQuadraticFormRe_eq_operator_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:31:51.023564+00:00
-- url     : https://prove2.me/theorems/02b4b3dc-58c8-5142-8682-8c100ee4c91b
-- title:
--   Olevskii Gram: complex Quadratic Form Re eq operator inner
-- statement:
--   The scaffold's complex quadratic form is the real part of the Euclidean operator form.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ComplexReduction.lean#L67-L73
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ComplexReduction.lean#L67-L73

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Definitions.hex_df.hex_83.Def_Lean_Code_ComplexReduction
set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open OlevskiiGram

theorem OlevskiiGram.complexQuadraticFormRe_eq_operator_inner
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℂ) :
    complexQuadraticFormRe A x =
      Complex.re (inner ℂ (WithLp.toLp 2 x)
        (matrixL2Operator A (WithLp.toLp 2 x))) := by sorry

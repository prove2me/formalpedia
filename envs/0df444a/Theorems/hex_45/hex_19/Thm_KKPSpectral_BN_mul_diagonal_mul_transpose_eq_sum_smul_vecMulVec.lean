-- Prove2me | Theorems.hex_45.hex_19.Thm_KKPSpectral_BN_mul_diagonal_mul_transpose_eq_sum_smul_vecMulVec
-- name    : KKPSpectral.BN.mul_diagonal_mul_transpose_eq_sum_smul_vecMulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:47:23.909223+00:00
-- url     : https://prove2.me/theorems/451964de-4458-5e2f-ae23-2925571fc709
-- title:
--   BN: mul diagonal mul transpose eq sum smul vec Mul Vec
-- statement:
--   The BN construction uses the mul diagonal mul transpose eq sum smul vec Mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L171-L178
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L171-L178

module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}

theorem KKPSpectral.BN.mul_diagonal_mul_transpose_eq_sum_smul_vecMulVec
    [Fintype n] [DecidableEq n] (U : Matrix n n ℝ) (d : n → ℝ) :
    U * diagonal d * Uᵀ =
      ∑ k, d k • vecMulVec (U.col k) (U.col k) := by sorry

alias «BN».«mul_diagonal_mul_transpose_eq_sum_smul_vecMulVec» := KKPSpectral.BN.mul_diagonal_mul_transpose_eq_sum_smul_vecMulVec

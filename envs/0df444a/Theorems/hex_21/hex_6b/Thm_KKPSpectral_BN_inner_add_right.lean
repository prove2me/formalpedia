-- Prove2me | Theorems.hex_21.hex_6b.Thm_KKPSpectral_BN_inner_add_right
-- name    : KKPSpectral.BN.inner_add_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:47:41.010227+00:00
-- url     : https://prove2.me/theorems/216bcf7c-3d98-52ef-b9f1-19c420a782d7
-- title:
--   BN: inner add right
-- statement:
--   The Frobenius pairing is additive in the second argument.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L51-L53
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L51-L53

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
variable [Fintype n]

theorem KKPSpectral.BN.inner_add_right (B C₁ C₂ : Matrix n n ℝ) :
    inner B (C₁ + C₂) = inner B C₁ + inner B C₂ := by sorry

alias «BN».«inner_add_right» := KKPSpectral.BN.inner_add_right

-- Prove2me | Theorems.hex_11.hex_b0.Thm_KKPSpectral_BN_inner_self
-- name    : KKPSpectral.BN.inner_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:47:43.497192+00:00
-- url     : https://prove2.me/theorems/11b0fca2-44e5-54dd-94c0-210b53b2fd00
-- title:
--   BN: inner self
-- statement:
--   The squared Frobenius norm is the sum of squares of entries.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L74-L76
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L74-L76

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

theorem KKPSpectral.BN.inner_self (B : Matrix n n ℝ) :
    inner B B = ∑ i, ∑ j, B i j ^ 2 := by sorry

alias «BN».«inner_self» := KKPSpectral.BN.inner_self

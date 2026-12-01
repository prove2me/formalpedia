-- Prove2me | Theorems.hex_44.hex_de.Thm_KKPSpectral_BN_inner_smul_right
-- name    : KKPSpectral.BN.inner_smul_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:47:42.424722+00:00
-- url     : https://prove2.me/theorems/44de590d-29da-55c7-9fd3-a17076420a0b
-- title:
--   BN: inner smul right
-- statement:
--   The Frobenius pairing is homogeneous in the second argument.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L61-L63
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L61-L63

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

theorem KKPSpectral.BN.inner_smul_right (r : ℝ) (B C : Matrix n n ℝ) :
    inner B (r • C) = r * inner B C := by sorry

alias «BN».«inner_smul_right» := KKPSpectral.BN.inner_smul_right

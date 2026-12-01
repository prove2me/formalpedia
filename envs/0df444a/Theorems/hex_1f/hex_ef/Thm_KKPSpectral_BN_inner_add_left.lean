-- Prove2me | Theorems.hex_1f.hex_ef.Thm_KKPSpectral_BN_inner_add_left
-- name    : KKPSpectral.BN.inner_add_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:47:40.040179+00:00
-- url     : https://prove2.me/theorems/1fef69eb-4d48-55b9-8ef1-b6cf041a9970
-- title:
--   BN: inner add left
-- statement:
--   The Frobenius pairing is additive in the first argument.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L46-L48
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L46-L48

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

theorem KKPSpectral.BN.inner_add_left (B₁ B₂ C : Matrix n n ℝ) :
    inner (B₁ + B₂) C = inner B₁ C + inner B₂ C := by sorry

alias «BN».«inner_add_left» := KKPSpectral.BN.inner_add_left

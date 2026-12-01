-- Prove2me | Theorems.hex_06.hex_e8.Thm_KKPSpectral_BN_inner_eq_sum
-- name    : KKPSpectral.BN.inner_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:47:24.494285+00:00
-- url     : https://prove2.me/theorems/06e866c1-9669-502d-b567-b870b577cca1
-- title:
--   BN: inner eq sum
-- statement:
--   Expanding the Frobenius pairing as an entrywise sum. This identity does not
--   require symmetry of either argument; in particular it yields the
--   Frobenius–Hadamard formula for a symmetric first factor.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L68-L71
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L68-L71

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

theorem KKPSpectral.BN.inner_eq_sum (B C : Matrix n n ℝ) :
    inner B C = ∑ i, ∑ j, B i j * C i j := by sorry

alias «BN».«inner_eq_sum» := KKPSpectral.BN.inner_eq_sum

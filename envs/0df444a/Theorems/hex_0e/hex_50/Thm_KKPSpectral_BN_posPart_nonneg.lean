-- Prove2me | Theorems.hex_0e.hex_50.Thm_KKPSpectral_BN_posPart_nonneg
-- name    : KKPSpectral.BN.posPart_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:47:44.050512+00:00
-- url     : https://prove2.me/theorems/0e506a6f-09f4-5965-9922-c7f0afe232d5
-- title:
--   BN: pos Part nonneg
-- statement:
--   The BN construction uses the pos Part nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L91-L93
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L91-L93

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

theorem KKPSpectral.BN.posPart_nonneg (X : Matrix m n ℝ) (i : m) (j : n) :
    0 ≤ posPart X i j := by sorry

alias «BN».«posPart_nonneg» := KKPSpectral.BN.posPart_nonneg

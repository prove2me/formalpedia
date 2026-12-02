-- Prove2me | Theorems.hex_15.hex_6b.Thm_KKPSpectral_BN_inner_vecMulVec_vecMulVec
-- name    : KKPSpectral.BN.inner_vecMulVec_vecMulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:57:47.904704+00:00
-- url     : https://prove2.me/theorems/156b9972-49ac-58da-96fa-21d2078cefbe
-- title:
--   BN: inner vec Mul Vec vec Mul Vec
-- statement:
--   The BN construction uses the inner vec Mul Vec vec Mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Variational.lean#L354-L357
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Variational.lean#L354-L357

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Definitions.hex_b8.hex_d1.Def_KKPSpectral_BN_Spectral_Variational
set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section

theorem KKPSpectral.BN.inner_vecMulVec_vecMulVec (u v : n → ℝ) :
    inner (vecMulVec u u) (vecMulVec v v) = (u ⬝ᵥ v) ^ 2 := by sorry

alias «BN».«inner_vecMulVec_vecMulVec» := KKPSpectral.BN.inner_vecMulVec_vecMulVec

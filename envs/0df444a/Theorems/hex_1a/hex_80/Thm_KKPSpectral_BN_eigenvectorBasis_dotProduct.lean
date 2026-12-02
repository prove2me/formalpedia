-- Prove2me | Theorems.hex_1a.hex_80.Thm_KKPSpectral_BN_eigenvectorBasis_dotProduct
-- name    : KKPSpectral.BN.eigenvectorBasis_dotProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:58:01.601931+00:00
-- url     : https://prove2.me/theorems/1a80b82f-c9d6-506a-8c5b-72ce5733f906
-- title:
--   BN: eigenvector Basis dot Product
-- statement:
--   The BN construction uses the eigenvector Basis dot Product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Variational.lean#L44-L49
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Variational.lean#L44-L49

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

theorem KKPSpectral.BN.eigenvectorBasis_dotProduct (hB : B.IsHermitian) {i j : n} (hij : i ≠ j) :
    (hB.eigenvectorBasis i : n → ℝ) ⬝ᵥ (hB.eigenvectorBasis j : n → ℝ) = 0 := by sorry

alias «BN».«eigenvectorBasis_dotProduct» := KKPSpectral.BN.eigenvectorBasis_dotProduct

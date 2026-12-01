-- Prove2me | Theorems.hex_33.hex_d2.Thm_KKPSpectral_BN_F_eq
-- name    : KKPSpectral.BN.F_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:48:53.793173+00:00
-- url     : https://prove2.me/theorems/33d2223b-224d-5a76-85e9-de6dc3002c7c
-- title:
--   BN: F eq
-- statement:
--   The BN construction uses the F eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Spectrum.lean#L57-L62
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Spectrum.lean#L57-L62

module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}

theorem KKPSpectral.BN.F_eq (hA : A.IsHermitian) [Nontrivial n] :
    F hA = (max (lambdaMax hA) 0) ^ 2 + (max (lambdaSecond hA) 0) ^ 2 := by sorry

alias «BN».«F_eq» := KKPSpectral.BN.F_eq

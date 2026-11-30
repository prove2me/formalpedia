-- Prove2me | Theorems.hex_0d.hex_b0.Thm_DirichletTransform_IsCarlsonGammaRegular_ascPochhammer_ne_zero
-- name    : DirichletTransform.IsCarlsonGammaRegular.ascPochhammer_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:40.022866+00:00
-- url     : https://prove2.me/theorems/0db00c26-b4c3-4932-a1b0-0866ac391bca
-- title:
--   Is Carlson Gamma Regular: asc Pochhammer ne zero
-- statement:
--   No ascending Pochhammer factor vanishes at a Gamma-regular argument.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Gamma.lean#L122-L128
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Gamma.lean#L122-L128

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
set_option autoImplicit true
@[expose] public section
open Finset Polynomial
open Complex
public section
noncomputable section
open DirichletTransform

theorem DirichletTransform.IsCarlsonGammaRegular.ascPochhammer_ne_zero {w : ℂ}
    (hw : IsCarlsonGammaRegular w) (n : ℕ) :
    (ascPochhammer ℂ n).eval w ≠ 0 := by sorry

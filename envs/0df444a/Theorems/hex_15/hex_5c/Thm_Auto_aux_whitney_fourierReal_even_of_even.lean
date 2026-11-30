-- Prove2me | Theorems.hex_15.hex_5c.Thm_Auto_aux_whitney_fourierReal_even_of_even
-- name    : Auto.aux_whitney_fourierReal_even_of_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:01:24.931843+00:00
-- url     : https://prove2.me/theorems/155c9b19-dccd-4175-80d9-4c48d4995f86
-- title:
--   Auto: aux whitney fourier Real even of even
-- statement:
--   The Auto construction uses the aux whitney fourier Real even of even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5164-L5175
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5164-L5175

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_whitney_fourierReal_even_of_even (f : ℝ → ℝ)
    (heven : ∀ x : ℝ, f (-x) = f x) (xi : ℝ) :
    aux_fourierReal f (-xi) = aux_fourierReal f xi := by sorry

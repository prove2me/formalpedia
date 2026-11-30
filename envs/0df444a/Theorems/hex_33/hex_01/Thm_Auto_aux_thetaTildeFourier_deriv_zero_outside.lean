-- Prove2me | Theorems.hex_33.hex_01.Thm_Auto_aux_thetaTildeFourier_deriv_zero_outside
-- name    : Auto.aux_thetaTildeFourier_deriv_zero_outside
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:06:42.976163+00:00
-- url     : https://prove2.me/theorems/3301c87b-da20-45be-8b5a-ae8668d3be24
-- title:
--   Auto: aux theta Tilde Fourier deriv zero outside
-- statement:
--   The Auto construction uses the aux theta Tilde Fourier deriv zero outside property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L5019-L5038
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L5019-L5038

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.aux_thetaTildeFourier_deriv_zero_outside
    (b : windowBasedBumpFunctions) (m : ℕ) (xi : ℝ)
    (hxi : xi ∉ aux_frequencyAnnulus) :
    iteratedDeriv m (aux_thetaTildeFourier b) xi = 0 := by sorry

-- Prove2me | Theorems.hex_18.hex_d0.Thm_Auto_aux_windowRescale_fourier_zero_of_inv_lt_abs
-- name    : Auto.aux_windowRescale_fourier_zero_of_inv_lt_abs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:33:54.377379+00:00
-- url     : https://prove2.me/theorems/18d076f2-5c82-56df-b46a-0a2a20d2e0ad
-- title:
--   Auto: aux window Rescale fourier zero of inv lt abs
-- statement:
--   The Auto construction uses the aux window Rescale fourier zero of inv lt abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L2895-L2903
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L2895-L2903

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

theorem Auto.aux_windowRescale_fourier_zero_of_inv_lt_abs
    (phi : SchwartzMap ℝ ℝ) (hwin : cnWindow C_uniPair N_uniPair phi)
    {t : ℝ} (ht : 0 < t) (xi : ℝ) (hxi : t⁻¹ < |xi|) :
    FourierTransform.fourier (fun x : ℝ => (aux_windowRescale phi t x : ℂ)) xi = 0 := by sorry

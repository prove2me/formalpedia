-- Prove2me | Theorems.hex_33.hex_1e.Thm_Auto_aux_fourier_sub_of_integrable
-- name    : Auto.aux_fourier_sub_of_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:23:06.73064+00:00
-- url     : https://prove2.me/theorems/331e9bd8-8497-5eb9-9668-86fa69bd648f
-- title:
--   Auto: aux fourier sub of integrable
-- statement:
--   Fourier transform commutes with subtraction for integrable real-valued functions.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1968-L1999
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1968-L1999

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

theorem Auto.aux_fourier_sub_of_integrable (f g : ℝ → ℝ)
    (hf : Integrable f) (hg : Integrable g) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ => ((f x - g x : ℝ) : ℂ)) xi =
      FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) xi -
        FourierTransform.fourier (fun x : ℝ => (g x : ℂ)) xi := by sorry

-- Prove2me | Theorems.hex_38.hex_8a.Thm_Auto_aux_nonWhitneyCorrection_fourier_cancel
-- name    : Auto.aux_nonWhitneyCorrection_fourier_cancel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:58:37.000185+00:00
-- url     : https://prove2.me/theorems/388a4533-b549-5caf-9cb9-f41ae676b405
-- title:
--   Auto: aux non Whitney Correction fourier cancel
-- statement:
--   The correction has the anti-diagonal cancellation required by reduction data.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3050-L3104
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3050-L3104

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

theorem Auto.aux_nonWhitneyCorrection_fourier_cancel
    (a : ℤ → ℝ) (ha : SpacedSequence a) (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) (j : ℤ) (xi : ℝ) :
    aux_fourierPlane (aux_nonWhitneyCorrection phi0 phi1 a j) (xi, -xi) = 0 := by sorry

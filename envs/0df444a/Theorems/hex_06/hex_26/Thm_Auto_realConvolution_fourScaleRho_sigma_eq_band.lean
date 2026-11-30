-- Prove2me | Theorems.hex_06.hex_26.Thm_Auto_realConvolution_fourScaleRho_sigma_eq_band
-- name    : Auto.realConvolution_fourScaleRho_sigma_eq_band
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:53:35.928365+00:00
-- url     : https://prove2.me/theorems/0626d50b-b305-560c-a6e3-f242eb0e12bb
-- title:
--   Auto: real Convolution four Scale Rho sigma eq band
-- statement:
--   The Auto construction uses the real Convolution four Scale Rho sigma eq band property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L190-L226
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L190-L226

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

theorem Auto.realConvolution_fourScaleRho_sigma_eq_band
    {a : ℤ → ℝ} (ha : SpacedSequence a) (j : ℤ)
    (lambdaMinus lambdaPlus : ℝ) (hlambdaMinus : 0 < lambdaMinus)
    (hlambdaPlus : 0 < lambdaPlus)
    (hscales : 2 * a (j - 1) ≤ 2 * lambdaMinus ∧
      2 * lambdaMinus ≤ lambdaPlus ∧ lambdaPlus ≤ a j) :
    realConvolution
      (fun x => (fourScaleGaussianRho
        (FourierTransform.fourier (fun y : ℝ => (standardBump y : ℂ)))
        (a (j - 1)) (a j) lambdaMinus lambdaPlus (-(1 / 2 : ℝ)) x).re)
      (squareRootGaussianDifference a ha j) =
      fun x => standardBumpRescale lambdaMinus x - standardBumpRescale lambdaPlus x := by sorry

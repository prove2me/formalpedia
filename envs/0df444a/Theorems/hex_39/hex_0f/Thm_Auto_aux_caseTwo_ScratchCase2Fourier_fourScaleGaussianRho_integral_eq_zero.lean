-- Prove2me | Theorems.hex_39.hex_0f.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_fourScaleGaussianRho_integral_eq_zero
-- name    : Auto.aux_caseTwo.ScratchCase2Fourier.fourScaleGaussianRho_integral_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:21:20.274841+00:00
-- url     : https://prove2.me/theorems/390f24fa-64fd-5599-9a13-4bd3d8c0d47c
-- title:
--   Scratch Case2 Fourier: four Scale Gaussian Rho integral eq zero
-- statement:
--   The Scratch Case2 Fourier construction uses the four Scale Gaussian Rho integral eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8067-L8114
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8067-L8114

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Fourier

theorem Auto.aux_caseTwo.ScratchCase2Fourier.fourScaleGaussianRho_integral_eq_zero
    (phi phiHat : ℝ → ℂ) (hphi : MemW0 phi)
    (hphiHat : phiHat = FourierTransform.fourier phi)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hplateau : ∀ xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat xi = 1)
    {muMinus muPlus lambdaMinus lambdaPlus nu : ℝ}
    (hmuMinus : 0 < muMinus)
    (hscales : 2 * muMinus ≤ 2 * lambdaMinus ∧
      2 * lambdaMinus ≤ lambdaPlus ∧ lambdaPlus ≤ muPlus)
    (hrho : MemW0 (fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu)) :
    ∫ x : ℝ, fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu x = 0 := by sorry

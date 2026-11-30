-- Prove2me | Theorems.hex_01.hex_43.Thm_Auto_aux_fourierReal_realConvolution_nRho_sigma_positive
-- name    : Auto.aux_fourierReal_realConvolution_nRho_sigma_positive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:08:23.47614+00:00
-- url     : https://prove2.me/theorems/01430b83-e3f0-5afb-8c01-6559f9babac9
-- title:
--   Auto: aux fourier Real real Convolution n Rho sigma positive
-- statement:
--   Raw Fourier identity for the interior positive-band one-dimensional convolution.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4198-L4228
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4198-L4228

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section

theorem Auto.aux_fourierReal_realConvolution_nRho_sigma_positive
    {n : ℕ} (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (hzero : ι.1.1 ≠ 0) (hpositive : 0 < ι.1.1) (hk : γ.k < n - 1) (u : ℝ) :
    aux_fourierReal
      (realConvolution (nMultiplierRho γ hkn ι i j) (sigmaMultiplier γ ι i j)) u =
      FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
          (((2 : ℝ) ^ (ι.1.1 - 1) * γ.scales i 1
            (j + (geometricDelta γ : ℤ))) * u) -
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
          (((2 : ℝ) ^ ι.1.1 * γ.scales i 1
            (j + (geometricDelta γ : ℤ))) * u) := by sorry

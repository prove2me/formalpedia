-- Prove2me | Theorems.hex_14.hex_74.Thm_Auto_aux_fourierReal_realConvolution_nRho_sigmaSq_vertical
-- name    : Auto.aux_fourierReal_realConvolution_nRho_sigmaSq_vertical
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:11:47.725553+00:00
-- url     : https://prove2.me/theorems/147456d3-356a-5141-8dae-9e253471a000
-- title:
--   Auto: aux fourier Real real Convolution n Rho sigma Sq vertical
-- statement:
--   Raw Fourier identity for the endpoint central-band double convolution.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4441-L4467
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4441-L4467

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

theorem Auto.aux_fourierReal_realConvolution_nRho_sigmaSq_vertical
    {n : ℕ} (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (hzero : ι.1.1 = 0) (hk : ¬ γ.k < n - 1) (u : ℝ) :
    aux_fourierReal
      (realConvolution (nMultiplierRho γ hkn ι i j)
        (realConvolution (sigmaMultiplier γ ι i j) (sigmaMultiplier γ ι i j))) u =
      FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
          (γ.scales i 1 (j + ι.1.2 - 1) * u) -
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
          (γ.scales i 1 (j + ι.1.2) * u) := by sorry

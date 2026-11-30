-- Prove2me | Theorems.hex_11.hex_13.Thm_Auto_aux_fourierReal_nMultiplierRho_vertical
-- name    : Auto.aux_fourierReal_nMultiplierRho_vertical
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:27:11.345429+00:00
-- url     : https://prove2.me/theorems/1113cd83-3ef9-5f83-b27d-2a0d7887d836
-- title:
--   Auto: aux fourier Real n Multiplier Rho vertical
-- statement:
--   The raw Fourier transform of the central-band N kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3825-L3855
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3825-L3855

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

theorem Auto.aux_fourierReal_nMultiplierRho_vertical {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hzero : ι.1.1 = 0) (u : ℝ) :
    aux_fourierReal (nMultiplierRho γ hkn ι i j) u =
      fourScaleGaussianRhoFrequency
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
        (γ.scales i 1 (j + ι.1.2 - 1)) (γ.scales i 1 (j + ι.1.2))
        (γ.scales i 1 (j + ι.1.2 - 1)) (γ.scales i 1 (j + ι.1.2))
        (nMultiplierFourScaleExponent γ) u := by sorry

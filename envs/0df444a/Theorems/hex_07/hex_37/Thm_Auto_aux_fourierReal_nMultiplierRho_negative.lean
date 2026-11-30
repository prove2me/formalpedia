-- Prove2me | Theorems.hex_07.hex_37.Thm_Auto_aux_fourierReal_nMultiplierRho_negative
-- name    : Auto.aux_fourierReal_nMultiplierRho_negative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:27:52.151545+00:00
-- url     : https://prove2.me/theorems/0737b2cc-de7b-5286-a67e-7ec3f375d99b
-- title:
--   Auto: aux fourier Real n Multiplier Rho negative
-- statement:
--   The raw Fourier transform of the negative-band N kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3915-L3964
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3915-L3964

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

theorem Auto.aux_fourierReal_nMultiplierRho_negative {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hzero : ι.1.1 ≠ 0) (hnegative : ι.1.1 < 0) (u : ℝ) :
    aux_fourierReal (nMultiplierRho γ hkn ι i j) u =
      fourScaleGaussianRhoFrequency
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
        ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1))
        ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j - (geometricDelta γ : ℤ)))
        ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1))
        ((2 : ℝ) ^ (ι.1.1 + 1) * γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1))
        (nMultiplierFourScaleExponent γ) u := by sorry

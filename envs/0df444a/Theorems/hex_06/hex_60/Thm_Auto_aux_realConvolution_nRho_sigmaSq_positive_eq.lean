-- Prove2me | Theorems.hex_06.hex_60.Thm_Auto_aux_realConvolution_nRho_sigmaSq_positive_eq
-- name    : Auto.aux_realConvolution_nRho_sigmaSq_positive_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:14:23.134276+00:00
-- url     : https://prove2.me/theorems/0660dec8-2419-59eb-b958-72aa69bdd7b1
-- title:
--   Auto: aux real Convolution n Rho sigma Sq positive eq
-- statement:
--   The endpoint positive N-rho convolved with two sigma factors reconstructs L.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4582-L4622
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4582-L4622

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

theorem Auto.aux_realConvolution_nRho_sigmaSq_positive_eq
    {n : ℕ} (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (hzero : ι.1.1 ≠ 0) (hpositive : 0 < ι.1.1) (hk : ¬ γ.k < n - 1) :
    realConvolution (nMultiplierRho γ hkn ι i j)
      (realConvolution (sigmaMultiplier γ ι i j) (sigmaMultiplier γ ι i j)) =
      fun x => standardBumpRescale ((2 : ℝ) ^ (ι.1.1 - 1) *
        γ.scales i 1 (j + (geometricDelta γ : ℤ))) x -
        standardBumpRescale ((2 : ℝ) ^ ι.1.1 *
          γ.scales i 1 (j + (geometricDelta γ : ℤ))) x := by sorry

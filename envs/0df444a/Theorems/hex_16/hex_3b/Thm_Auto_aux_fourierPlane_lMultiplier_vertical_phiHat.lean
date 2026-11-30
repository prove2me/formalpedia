-- Prove2me | Theorems.hex_16.hex_3b.Thm_Auto_aux_fourierPlane_lMultiplier_vertical_phiHat
-- name    : Auto.aux_fourierPlane_lMultiplier_vertical_phiHat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:42:43.188678+00:00
-- url     : https://prove2.me/theorems/163b87c3-503b-4b25-83ff-5fc861b0efa0
-- title:
--   Auto: aux fourier Plane l Multiplier vertical phi Hat
-- statement:
--   Fourier-side bump factor in the central branch of `L`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1263-L1275
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1263-L1275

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

theorem Auto.aux_fourierPlane_lMultiplier_vertical_phiHat {n : ℕ}
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (hzero : ι.1.1 = 0) (ξ : RealPlane) :
    aux_fourierPlane (lMultiplier γ ι i j) ξ =
      aux_fourierPlane (hMultiplier γ i j) ξ *
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
          (γ.scales i 1 (j + ι.1.2 - 1) * (ξ.1 + ξ.2)) -
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
          (γ.scales i 1 (j + ι.1.2) * (ξ.1 + ξ.2))) := by sorry

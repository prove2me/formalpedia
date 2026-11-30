-- Prove2me | Theorems.hex_36.hex_86.Thm_Auto_aux_fourierPlane_lMultiplier_negative
-- name    : Auto.aux_fourierPlane_lMultiplier_negative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:33:45.779134+00:00
-- url     : https://prove2.me/theorems/3686939b-3b99-58f3-8416-d5d5bf34667c
-- title:
--   Auto: aux fourier Plane l Multiplier negative
-- statement:
--   Fourier factorization of `L` in the negative multiplier-index branch.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1090-L1123
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1090-L1123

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

theorem Auto.aux_fourierPlane_lMultiplier_negative {n : ℕ}
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (hzero : ι.1.1 ≠ 0) (hnegative : ι.1.1 < 0) (ξ : RealPlane) :
    aux_fourierPlane (lMultiplier γ ι i j) ξ =
      aux_fourierPlane (hMultiplier γ i j) ξ *
        aux_fourierReal (fun p : ℝ =>
          standardBumpRescale ((2 : ℝ) ^ ι.1.1 *
            γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) p -
          standardBumpRescale ((2 : ℝ) ^ (ι.1.1 + 1) *
            γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) p) (ξ.1 + ξ.2) := by sorry

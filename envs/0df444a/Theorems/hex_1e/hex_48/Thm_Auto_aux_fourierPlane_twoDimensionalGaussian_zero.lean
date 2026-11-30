-- Prove2me | Theorems.hex_1e.hex_48.Thm_Auto_aux_fourierPlane_twoDimensionalGaussian_zero
-- name    : Auto.aux_fourierPlane_twoDimensionalGaussian_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:36:08.776973+00:00
-- url     : https://prove2.me/theorems/1e488523-1871-5c6e-b273-424a388fcc12
-- title:
--   Auto: aux fourier Plane two Dimensional Gaussian zero
-- statement:
--   The identity-orientation two-dimensional Gaussian factors into one-dimensional transforms.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1379-L1390
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1379-L1390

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

theorem Auto.aux_fourierPlane_twoDimensionalGaussian_zero (q : Fin 2 → ℝ)
    (hq : ∀ r, 0 < q r) (ξ η : ℝ) :
    aux_fourierPlane (twoDimensionalGaussian q 0) (ξ, η) =
      (Auto.gaussian (q 0 * ξ) *
        Auto.gaussian (q 1 * η) : ℂ) := by sorry

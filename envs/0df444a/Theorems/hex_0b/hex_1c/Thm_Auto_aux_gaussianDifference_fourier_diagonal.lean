-- Prove2me | Theorems.hex_0b.hex_1c.Thm_Auto_aux_gaussianDifference_fourier_diagonal
-- name    : Auto.aux_gaussianDifference_fourier_diagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:41:46.554166+00:00
-- url     : https://prove2.me/theorems/0b1c3264-2f21-5d9f-9b40-6deaad01d63a
-- title:
--   Auto: aux gaussian Difference fourier diagonal
-- statement:
--   The Gaussian difference transforms to the difference of its two gamma Gaussian transforms.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1596-L1606
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1596-L1606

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

theorem Auto.aux_gaussianDifference_fourier_diagonal {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) (ξ : ℝ) :
    aux_fourierPlane (gaussianDifference γ i j) (ξ, -ξ) =
      aux_fourierPlane (gammaGaussian γ i (j - 1)) (ξ, -ξ) -
        aux_fourierPlane (gammaGaussian γ i j) (ξ, -ξ) := by sorry

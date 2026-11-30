-- Prove2me | Theorems.hex_32.hex_f3.Thm_Auto_aux_squareRootGaussianDifference_fourier_diagonal
-- name    : Auto.aux_squareRootGaussianDifference_fourier_diagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:40:39.047018+00:00
-- url     : https://prove2.me/theorems/32f36c5b-647f-5ec0-8d7c-af9231398fc2
-- title:
--   Auto: aux square Root Gaussian Difference fourier diagonal
-- statement:
--   The two anti-diagonal Fourier factors of a square-root Gaussian recover its difference.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1508-L1530
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1508-L1530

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

theorem Auto.aux_squareRootGaussianDifference_fourier_diagonal {a : ℤ → ℝ}
    (ha : SpacedSequence a) (j : ℤ) (ξ : ℝ) :
    aux_fourierReal (squareRootGaussianDifference a ha j) ξ *
      aux_fourierReal (squareRootGaussianDifference a ha j) (-ξ) =
      (Auto.gaussian (a (j - 1) * ξ) -
        Auto.gaussian (a j * ξ) : ℂ) := by sorry

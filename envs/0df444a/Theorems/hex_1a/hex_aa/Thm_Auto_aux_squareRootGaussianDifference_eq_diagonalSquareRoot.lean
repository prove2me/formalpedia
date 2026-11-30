-- Prove2me | Theorems.hex_1a.hex_aa.Thm_Auto_aux_squareRootGaussianDifference_eq_diagonalSquareRoot
-- name    : Auto.aux_squareRootGaussianDifference_eq_diagonalSquareRoot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:49:30.787652+00:00
-- url     : https://prove2.me/theorems/1aaacca5-fd3b-5350-8434-4881635e332f
-- title:
--   Auto: aux square Root Gaussian Difference eq diagonal Square Root
-- statement:
--   This auxiliary equality identifies `squareRootGaussianDifference` with the diagonal
--   square-root kernel from the preliminary estimates, so their decay theorems apply directly to
--   the multipliers $s_\gamma$.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L129-L136
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L129-L136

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

theorem Auto.aux_squareRootGaussianDifference_eq_diagonalSquareRoot {a : ℤ → ℝ}
    (ha : SpacedSequence a) (j : ℤ) (x : ℝ) :
    squareRootGaussianDifference a ha j x =
      diagonalSquareRoot (a (j - 1)) (a j) x := by sorry

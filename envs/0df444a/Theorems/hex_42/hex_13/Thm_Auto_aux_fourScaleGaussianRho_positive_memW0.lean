-- Prove2me | Theorems.hex_42.hex_13.Thm_Auto_aux_fourScaleGaussianRho_positive_memW0
-- name    : Auto.aux_fourScaleGaussianRho_positive_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:02:40.996642+00:00
-- url     : https://prove2.me/theorems/42131dd7-4e4f-4497-acc8-2b80479fc5c7
-- title:
--   Auto: aux four Scale Gaussian Rho positive mem W0
-- statement:
--   The positive-band scale tuple satisfies the four-scale hypotheses.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3616-L3641
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3616-L3641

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

theorem Auto.aux_fourScaleGaussianRho_positive_memW0 (a : ℤ → ℝ) (ha : SpacedSequence a)
    (r h : ℤ) (nu : ℝ) (hnu : nu ∈ Set.Ico (-1 : ℝ) 0) :
    MemW0 (fourScaleGaussianRho
      (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
      ((2 : ℝ) ^ h * a (r - 1)) ((2 : ℝ) ^ h * a r)
      ((2 : ℝ) ^ (h - 1) * a r) ((2 : ℝ) ^ h * a r) nu) := by sorry

-- Prove2me | Theorems.hex_34.hex_46.Thm_Auto_aux_gaussian_wOne_diag
-- name    : Auto.aux_gaussian_wOne_diag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:38:36.676132+00:00
-- url     : https://prove2.me/theorems/34469158-9fc7-53cf-9389-365c18c40bfc
-- title:
--   Auto: aux gaussian w One diag
-- statement:
--   The rotated diagonal frequency reduces to the second scale.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1459-L1470
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1459-L1470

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

theorem Auto.aux_gaussian_wOne_diag (a x : ℝ) :
    (Auto.gaussian
      (a * ((-x + -x) / Real.sqrt 2)) : ℂ) =
      (Auto.gaussian (Real.sqrt 2 * a * x) : ℂ) := by sorry

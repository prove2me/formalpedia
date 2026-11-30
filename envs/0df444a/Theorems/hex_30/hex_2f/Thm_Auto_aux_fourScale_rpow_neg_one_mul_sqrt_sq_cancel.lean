-- Prove2me | Theorems.hex_30.hex_2f.Thm_Auto_aux_fourScale_rpow_neg_one_mul_sqrt_sq_cancel
-- name    : Auto.aux_fourScale_rpow_neg_one_mul_sqrt_sq_cancel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:06:39.680289+00:00
-- url     : https://prove2.me/theorems/302f5c8d-4e4b-573a-b99a-1e2aa4c65f5c
-- title:
--   Auto: aux four Scale rpow neg one mul sqrt sq cancel
-- statement:
--   The Auto construction uses the aux four Scale rpow neg one mul sqrt sq cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4072-L4096
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4072-L4096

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

theorem Auto.aux_fourScale_rpow_neg_one_mul_sqrt_sq_cancel (c : ℂ) (g : ℝ)
    (hg : 0 ≤ g) (hzero : g = 0 → c = 0) :
    (c * ((g ^ (-1 : ℝ) : ℝ) : ℂ)) * (Real.sqrt g : ℂ) * (Real.sqrt g : ℂ) = c := by sorry

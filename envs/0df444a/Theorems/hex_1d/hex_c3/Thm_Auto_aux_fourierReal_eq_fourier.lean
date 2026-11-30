-- Prove2me | Theorems.hex_1d.hex_c3.Thm_Auto_aux_fourierReal_eq_fourier
-- name    : Auto.aux_fourierReal_eq_fourier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:13:43.217876+00:00
-- url     : https://prove2.me/theorems/1dc3ca4a-59c7-5162-b200-2d51cde23641
-- title:
--   Auto: aux fourier Real eq fourier
-- statement:
--   This identifies the raw one-dimensional Fourier integral with mathlib's transform.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1160-L1171
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1160-L1171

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

theorem Auto.aux_fourierReal_eq_fourier (f : ℝ → ℝ) (ξ : ℝ) :
    aux_fourierReal f ξ = FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) ξ := by sorry

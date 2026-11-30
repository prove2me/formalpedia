-- Prove2me | Theorems.hex_1f.hex_fd.Thm_Auto_aux_lMultiplierAtScale_sub_eq_convolution_difference
-- name    : Auto.aux_lMultiplierAtScale_sub_eq_convolution_difference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:54:57.865173+00:00
-- url     : https://prove2.me/theorems/1ffdc946-8b1d-5a04-943b-19cd730f2cf7
-- title:
--   Auto: aux l Multiplier At Scale sub eq convolution difference
-- statement:
--   The Auto construction uses the aux l Multiplier At Scale sub eq convolution difference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2426-L2439
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2426-L2439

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

theorem Auto.aux_lMultiplierAtScale_sub_eq_convolution_difference
    {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    lMultiplierAtScale γ s i j - lMultiplierAtScale γ t i j = fun v =>
      ∫ p : ℝ, hMultiplier γ i j (v.1 - p, v.2 - p) *
        (standardBumpRescale s p - standardBumpRescale t p) := by sorry

-- Prove2me | Theorems.hex_29.hex_2e.Thm_Auto_aux_caseOne_m1_distanceBall_scale_ratio_le
-- name    : Auto.aux_caseOne_m1_distanceBall_scale_ratio_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:05:45.464239+00:00
-- url     : https://prove2.me/theorems/292e92ab-8495-51ce-ad39-d05fe570f3d0
-- title:
--   Auto: aux case One m1 distance Ball scale ratio le
-- statement:
--   A scale in the H-kernel distance ball is smaller than the positive-band
--   N scale by the required dyadic factor.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6435-L6451
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6435-L6451

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.aux_caseOne_m1_distanceBall_scale_ratio_le {a b : ℤ → ℝ}
    (ha : SpacedSequence a) {d : ℕ} (hb : b ∈ sequenceDistanceBall a (d : WithTop ℕ))
    (h j : ℤ) :
    b j / ((2 : ℝ) ^ h * a (j + (d : ℤ))) ≤ (2 : ℝ) ^ (-h) := by sorry

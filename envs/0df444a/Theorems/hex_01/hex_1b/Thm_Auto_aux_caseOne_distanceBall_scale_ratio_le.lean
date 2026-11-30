-- Prove2me | Theorems.hex_01.hex_1b.Thm_Auto_aux_caseOne_distanceBall_scale_ratio_le
-- name    : Auto.aux_caseOne_distanceBall_scale_ratio_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:34:48.436442+00:00
-- url     : https://prove2.me/theorems/011be8f4-88e4-43c2-bcb2-f79f1e2a71bd
-- title:
--   Auto: aux case One distance Ball scale ratio le
-- statement:
--   Scratch: any scale in the H-kernel distance ball is smaller than a positive-band
--   N scale by the required factor.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2979-L2995
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2979-L2995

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

theorem Auto.aux_caseOne_distanceBall_scale_ratio_le {a b : ℤ → ℝ} (ha : SpacedSequence a)
    {d : ℕ} (hb : b ∈ sequenceDistanceBall a (d : WithTop ℕ))
    (h j : ℤ) :
    b j / ((2 : ℝ) ^ h * a (j + (d : ℤ))) ≤ (2 : ℝ) ^ (-h) := by sorry

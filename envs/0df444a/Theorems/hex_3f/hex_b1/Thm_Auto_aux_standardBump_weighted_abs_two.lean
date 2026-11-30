-- Prove2me | Theorems.hex_3f.hex_b1.Thm_Auto_aux_standardBump_weighted_abs_two
-- name    : Auto.aux_standardBump_weighted_abs_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:46:39.969585+00:00
-- url     : https://prove2.me/theorems/3fb179da-0900-5a14-a799-a36e35a20b0d
-- title:
--   Auto: aux standard Bump weighted abs two
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   combines the bounded and four-factor branches into the second sharp weighted estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3766-L3823
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3766-L3823

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_standardBump_weighted_abs_two (x : ℝ) :
    |x| ^ 2 * |standardBump x| ≤ 16 * (1 + x ^ 2)⁻¹ := by sorry

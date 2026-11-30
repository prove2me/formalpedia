-- Prove2me | Theorems.hex_2c.hex_ee.Thm_Auto_aux_standardBump_abs_le_threeHalves
-- name    : Auto.aux_standardBump_abs_le_threeHalves
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:44.792134+00:00
-- url     : https://prove2.me/theorems/2cee444e-7a8c-5da9-afe5-4c0e54cbaab4
-- title:
--   Auto: aux standard Bump abs le three Halves
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   gives the bounded branch of the low-order sinc estimates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3665-L3700
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3665-L3700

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

theorem Auto.aux_standardBump_abs_le_threeHalves (x : ℝ) :
    |standardBump x| ≤ 3 / 2 := by sorry

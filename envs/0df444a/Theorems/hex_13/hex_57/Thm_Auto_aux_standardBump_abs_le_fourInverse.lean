-- Prove2me | Theorems.hex_13.hex_57.Thm_Auto_aux_standardBump_abs_le_fourInverse
-- name    : Auto.aux_standardBump_abs_le_fourInverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:43:16.068332+00:00
-- url     : https://prove2.me/theorems/13573175-523f-5ebc-a4b6-cba6a99c0da7
-- title:
--   Auto: aux standard Bump abs le four Inverse
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   passes the four-factor inverse decay estimate from finite products to the standard bump.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3614-L3658
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3614-L3658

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

theorem Auto.aux_standardBump_abs_le_fourInverse (x : ℝ) (hx : x ≠ 0) :
    |standardBump x| ≤ 512 * (Real.pi * |x|)⁻¹ ^ 4 := by sorry

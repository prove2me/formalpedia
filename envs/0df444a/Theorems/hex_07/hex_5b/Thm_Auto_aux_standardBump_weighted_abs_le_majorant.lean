-- Prove2me | Theorems.hex_07.hex_5b.Thm_Auto_aux_standardBump_weighted_abs_le_majorant
-- name    : Auto.aux_standardBump_weighted_abs_le_majorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:46:31.268131+00:00
-- url     : https://prove2.me/theorems/075b6975-7830-4b0c-ac41-8e169fa175db
-- title:
--   Auto: aux standard Bump weighted abs le majorant
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   converts the arbitrary sinc-product decay into an integrable majorant for each polynomial
--   moment of the standard bump.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3306-L3360
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3306-L3360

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

theorem Auto.aux_standardBump_weighted_abs_le_majorant (N : ℕ) (x : ℝ) :
    |x| ^ N * |standardBump x| ≤
      (3 * (2 : ℝ) ^ ((N + 2) * (N + 2 - 1) / 2 + 2 * (N + 2))) *
        (1 + x ^ 2)⁻¹ := by sorry

-- Prove2me | Theorems.hex_3f.hex_d5.Thm_Auto_aux_inv_four_pi_sq_lt_one_36
-- name    : Auto.aux_inv_four_pi_sq_lt_one_36
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:51:36.197108+00:00
-- url     : https://prove2.me/theorems/3fd5f01a-2c2d-4339-ba72-205c6d3140d6
-- title:
--   Auto: aux inv four pi sq lt one 36
-- statement:
--   The Auto construction uses the aux inv four pi sq lt one 36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10919-L10929
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10919-L10929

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

theorem Auto.aux_inv_four_pi_sq_lt_one_36 :
    (4 * Real.pi ^ 2)⁻¹ < (1 / 36 : ℝ) := by sorry

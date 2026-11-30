-- Prove2me | Theorems.hex_3b.hex_b2.Thm_Auto_aux_standardBumpRadiusSum_formula
-- name    : Auto.aux_standardBumpRadiusSum_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:30.171915+00:00
-- url     : https://prove2.me/theorems/3bb2cd6d-5e84-5875-9271-4e0f1ad60fd1
-- title:
--   Auto: aux standard Bump Radius Sum formula
-- statement:
--   For `Auto.standardBumpProperties`, this evaluates the finite
--    geometric radius sum.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L724-L732
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L724-L732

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

theorem Auto.aux_standardBumpRadiusSum_formula (n : ℕ) :
    aux_standardBumpRadiusSum n =
      1 / 4 - (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by sorry

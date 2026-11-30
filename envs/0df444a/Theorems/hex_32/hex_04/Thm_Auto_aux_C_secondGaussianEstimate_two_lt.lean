-- Prove2me | Theorems.hex_32.hex_04.Thm_Auto_aux_C_secondGaussianEstimate_two_lt
-- name    : Auto.aux_C_secondGaussianEstimate_two_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:55:09.898619+00:00
-- url     : https://prove2.me/theorems/3204e678-10dd-40ae-a7e5-9bcb2a9f1a3a
-- title:
--   Auto: aux C second Gaussian Estimate two lt
-- statement:
--   The Auto construction uses the aux C second Gaussian Estimate two lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14014-L14018
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14014-L14018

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

theorem Auto.aux_C_secondGaussianEstimate_two_lt :
    C_secondGaussianEstimate 2 < (2 : ℝ) ^ 38 := by sorry

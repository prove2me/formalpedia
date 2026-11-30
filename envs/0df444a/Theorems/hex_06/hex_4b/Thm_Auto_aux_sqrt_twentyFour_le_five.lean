-- Prove2me | Theorems.hex_06.hex_4b.Thm_Auto_aux_sqrt_twentyFour_le_five
-- name    : Auto.aux_sqrt_twentyFour_le_five
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:53:12.653219+00:00
-- url     : https://prove2.me/theorems/064b9310-b910-4ce8-8051-1a95eaf62bb4
-- title:
--   Auto: aux sqrt twenty Four le five
-- statement:
--   The Auto construction uses the aux sqrt twenty Four le five property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12356-L12358
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12356-L12358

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

theorem Auto.aux_sqrt_twentyFour_le_five : Real.sqrt 24 ≤ 5 := by sorry

-- Prove2me | Theorems.hex_3b.hex_52.Thm_Auto_aux_rpow_twentyFour_five_halves_le
-- name    : Auto.aux_rpow_twentyFour_five_halves_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:05:44.365042+00:00
-- url     : https://prove2.me/theorems/3b5261f0-8630-4332-b59f-a10f92c25612
-- title:
--   Auto: aux rpow twenty Four five halves le
-- statement:
--   The Auto construction uses the aux rpow twenty Four five halves le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12360-L12374
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12360-L12374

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

theorem Auto.aux_rpow_twentyFour_five_halves_le :
    Real.rpow 24 (5 / 2 : ℝ) ≤ 2880 := by sorry

-- Prove2me | Theorems.hex_28.hex_40.Thm_Auto_aux_sinc_sub_one_sq_bound
-- name    : Auto.aux_sinc_sub_one_sq_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:43:44.700168+00:00
-- url     : https://prove2.me/theorems/2840bf67-7167-475c-94dc-a63b43e948a6
-- title:
--   Auto: aux sinc sub one sq bound
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   is the quadratic Taylor remainder estimate that makes the sinc-factor deviations summable on
--   compact intervals.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L491-L509
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L491-L509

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

theorem Auto.aux_sinc_sub_one_sq_bound (t : ℝ) :
    |Real.sinc t - 1| ≤ t ^ 2 := by sorry

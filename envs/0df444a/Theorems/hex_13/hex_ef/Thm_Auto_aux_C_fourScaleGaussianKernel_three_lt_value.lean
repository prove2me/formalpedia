-- Prove2me | Theorems.hex_13.hex_ef.Thm_Auto_aux_C_fourScaleGaussianKernel_three_lt_value
-- name    : Auto.aux_C_fourScaleGaussianKernel_three_lt_value
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:08.510802+00:00
-- url     : https://prove2.me/theorems/13eff1e2-8812-5007-af53-82eea4ff3f63
-- title:
--   Auto: aux C four Scale Gaussian Kernel three lt value
-- statement:
--   Sharp finite value for the four-scale Gaussian kernel constant at order three.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15636-L15663
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15636-L15663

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

theorem Auto.aux_C_fourScaleGaussianKernel_three_lt_value :
    C_fourScaleGaussianKernel 3 < 6136564156458101504 := by sorry

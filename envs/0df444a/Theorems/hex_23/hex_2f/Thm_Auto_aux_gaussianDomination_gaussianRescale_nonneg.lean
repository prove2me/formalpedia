-- Prove2me | Theorems.hex_23.hex_2f.Thm_Auto_aux_gaussianDomination_gaussianRescale_nonneg
-- name    : Auto.aux_gaussianDomination_gaussianRescale_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:38.166826+00:00
-- url     : https://prove2.me/theorems/232fe443-f5dd-57bd-ba0c-6a6656ece07c
-- title:
--   Auto: aux gaussian Domination gaussian Rescale nonneg
-- statement:
--   For `Auto.gaussianDomination` and `gaussianDomination`, this
--    records nonnegativity of a
--   rescaled Gaussian at a positive scale.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6356-L6359
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6356-L6359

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

theorem Auto.aux_gaussianDomination_gaussianRescale_nonneg {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 ≤ gaussianRescale t x := by sorry

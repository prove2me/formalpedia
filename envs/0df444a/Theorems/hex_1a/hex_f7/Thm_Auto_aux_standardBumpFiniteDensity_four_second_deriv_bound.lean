-- Prove2me | Theorems.hex_1a.hex_f7.Thm_Auto_aux_standardBumpFiniteDensity_four_second_deriv_bound
-- name    : Auto.aux_standardBumpFiniteDensity_four_second_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:45:58.991382+00:00
-- url     : https://prove2.me/theorems/1af7575f-2bc3-438f-84a0-98057cad8d8b
-- title:
--   Auto: aux standard Bump Finite Density four second deriv bound
-- statement:
--   For the sharp finite-density derivative bounds used by `existsUniversalPair`, bound the
--   second derivative of the fourth finite density.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2645-L2650
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2645-L2650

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

theorem Auto.aux_standardBumpFiniteDensity_four_second_deriv_bound (x : ℝ) :
    |deriv (deriv (aux_standardBumpFiniteDensity 4)) x| ≤ 128 := by sorry

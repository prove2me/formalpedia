-- Prove2me | Theorems.hex_08.hex_ff.Thm_Auto_aux_standardBumpRadius_eq_zpow
-- name    : Auto.aux_standardBumpRadius_eq_zpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:14:45.414932+00:00
-- url     : https://prove2.me/theorems/08ff33c5-0205-4d61-be09-65b86f736107
-- title:
--   Auto: aux standard Bump Radius eq zpow
-- statement:
--   For `Auto.standardBumpProperties`, this identifies the
--    manuscript's short radius with its
--   nonnegative geometric expression.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L752-L759
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L752-L759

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

theorem Auto.aux_standardBumpRadius_eq_zpow (i : ℕ) :
    aux_standardBumpRadius i = (2 : ℝ) ^ (-(i : ℤ) - 3) := by sorry

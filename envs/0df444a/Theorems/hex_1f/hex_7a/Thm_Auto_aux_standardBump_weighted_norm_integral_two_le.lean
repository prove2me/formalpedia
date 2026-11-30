-- Prove2me | Theorems.hex_1f.hex_7a.Thm_Auto_aux_standardBump_weighted_norm_integral_two_le
-- name    : Auto.aux_standardBump_weighted_norm_integral_two_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:46:55.038407+00:00
-- url     : https://prove2.me/theorems/1f7a9255-1db0-4af0-a447-de1d7231eb06
-- title:
--   Auto: aux standard Bump weighted norm integral two le
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this integrates the second sharp weighted
--   estimate used for the low Fourier derivative order.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3850-L3863
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3850-L3863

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

theorem Auto.aux_standardBump_weighted_norm_integral_two_le :
    ∫ x : ℝ, |x| ^ 2 * ‖(standardBump x : ℂ)‖ ≤ 64 := by sorry

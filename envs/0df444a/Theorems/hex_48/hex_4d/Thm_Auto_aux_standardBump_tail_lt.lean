-- Prove2me | Theorems.hex_48.hex_4d.Thm_Auto_aux_standardBump_tail_lt
-- name    : Auto.aux_standardBump_tail_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:45:06.315654+00:00
-- url     : https://prove2.me/theorems/484d0512-70f7-52d2-91f5-b2d69e290b72
-- title:
--   Auto: aux standard Bump tail lt
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_linfConvergence`, this makes the uniform tail from the two-sinc majorant
--   quantitative.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2126-L2142
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2126-L2142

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

theorem Auto.aux_standardBump_tail_lt (ε x : ℝ) (hε : 0 < ε)
    (hx : max 1 (24 / ε) < |x|) :
    24 * (1 + x ^ 2)⁻¹ < ε := by sorry

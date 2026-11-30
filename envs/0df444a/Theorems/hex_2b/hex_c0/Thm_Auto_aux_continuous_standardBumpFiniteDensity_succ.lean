-- Prove2me | Theorems.hex_2b.hex_c0.Thm_Auto_aux_continuous_standardBumpFiniteDensity_succ
-- name    : Auto.aux_continuous_standardBumpFiniteDensity_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:43:34.022563+00:00
-- url     : https://prove2.me/theorems/2bc05b63-6055-5870-a1a3-a580a54917b4
-- title:
--   Auto: aux continuous standard Bump Finite Density succ
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierShape`, this propagates continuity through every later finite
--   convolution density.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2343-L2359
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2343-L2359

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

theorem Auto.aux_continuous_standardBumpFiniteDensity_succ (n : ℕ) :
    Continuous (aux_standardBumpFiniteDensity (n + 1)) := by sorry

-- Prove2me | Theorems.hex_05.hex_12.Thm_Auto_aux_fourier_standardBump_eq_one_on
-- name    : Auto.aux_fourier_standardBump_eq_one_on
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:15:26.329066+00:00
-- url     : https://prove2.me/theorems/051228ef-4439-5c40-bfe3-4ccb5a835522
-- title:
--   Auto: aux fourier standard Bump eq one on
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierShape`, this transfers the finite plateau bounds to the limiting
--   Fourier transform.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3012-L3025
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3012-L3025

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

theorem Auto.aux_fourier_standardBump_eq_one_on (xi : ℝ)
    (hxi : xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    𝓕 (fun x : ℝ => (standardBump x : ℂ)) xi = 1 := by sorry

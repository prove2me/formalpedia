-- Prove2me | Theorems.hex_36.hex_02.Thm_Auto_aux_standardBump_fourier_iteratedDeriv_support
-- name    : Auto.aux_standardBump_fourier_iteratedDeriv_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:48:43.488806+00:00
-- url     : https://prove2.me/theorems/3602173c-0441-5a1a-8b40-f985433de359
-- title:
--   Auto: aux standard Bump fourier iterated Deriv support
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this specializes the existing preservation of
--   topological support under iterated derivatives to the Fourier transform of the standard bump.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4098-L4103
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4098-L4103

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

theorem Auto.aux_standardBump_fourier_iteratedDeriv_support (n : ℕ) :
    tsupport (iteratedDeriv n
      (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))) ⊆
      Set.Icc (-1 : ℝ) 1 := by sorry

-- Prove2me | Theorems.hex_3b.hex_50.Thm_Auto_aux_fourier_standardBumpComplexIntervalIndicator_sinc
-- name    : Auto.aux_fourier_standardBumpComplexIntervalIndicator_sinc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:54.675693+00:00
-- url     : https://prove2.me/theorems/3b504369-55f0-5418-9678-d338c3633a34
-- title:
--   Auto: aux fourier standard Bump Complex Interval Indicator sinc
-- statement:
--   For `Auto.standardBumpProperties`, this evaluates the
--    preceding interval integral in the
--   sinc normalization.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1481-L1507
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1481-L1507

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

theorem Auto.aux_fourier_standardBumpComplexIntervalIndicator_sinc (r x : ℝ) (hr : 0 ≤ r) :
    𝓕 (aux_standardBumpComplexIntervalIndicator r) x =
      (2 * r * Real.sinc (2 * Real.pi * r * x) : ℂ) := by sorry

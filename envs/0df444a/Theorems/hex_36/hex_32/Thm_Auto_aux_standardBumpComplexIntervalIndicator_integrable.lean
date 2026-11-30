-- Prove2me | Theorems.hex_36.hex_32.Thm_Auto_aux_standardBumpComplexIntervalIndicator_integrable
-- name    : Auto.aux_standardBumpComplexIntervalIndicator_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:09:49.72781+00:00
-- url     : https://prove2.me/theorems/363231b1-caa9-5ceb-ae42-a829cfd6acb4
-- title:
--   Auto: aux standard Bump Complex Interval Indicator integrable
-- statement:
--   For `Auto.standardBumpProperties`, the complex interval
--    indicator is integrable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1443-L1447
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1443-L1447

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

theorem Auto.aux_standardBumpComplexIntervalIndicator_integrable (r : ℝ) :
    Integrable (aux_standardBumpComplexIntervalIndicator r) := by sorry

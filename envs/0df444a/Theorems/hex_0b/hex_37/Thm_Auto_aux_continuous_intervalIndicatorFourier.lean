-- Prove2me | Theorems.hex_0b.hex_37.Thm_Auto_aux_continuous_intervalIndicatorFourier
-- name    : Auto.aux_continuous_intervalIndicatorFourier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:37:41.071482+00:00
-- url     : https://prove2.me/theorems/0b375e20-f729-4e9d-978b-a2627eeb961c
-- title:
--   Auto: aux continuous interval Indicator Fourier
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_l1Convergence`, this is the continuity of the interval Fourier factor
--   needed for the measurability of the finite products.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1833-L1839
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1833-L1839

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

theorem Auto.aux_continuous_intervalIndicatorFourier (r : ℝ) :
    Continuous (aux_intervalIndicatorFourier r) := by sorry

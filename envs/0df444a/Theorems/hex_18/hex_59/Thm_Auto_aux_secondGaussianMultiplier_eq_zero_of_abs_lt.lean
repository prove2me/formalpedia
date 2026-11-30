-- Prove2me | Theorems.hex_18.hex_59.Thm_Auto_aux_secondGaussianMultiplier_eq_zero_of_abs_lt
-- name    : Auto.aux_secondGaussianMultiplier_eq_zero_of_abs_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:41.999276+00:00
-- url     : https://prove2.me/theorems/1859cacc-25d7-553a-8f72-cbe9d3953a12
-- title:
--   Auto: aux second Gaussian Multiplier eq zero of abs lt
-- statement:
--   For `Auto.secondGaussianEstimate`, the plateau forces the
--    multiplier to vanish near
--   the origin.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13092-L13111
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13092-L13111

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

theorem Auto.aux_secondGaussianMultiplier_eq_zero_of_abs_lt (phiHat : ℝ → ℂ)
    (mu lambda t nu : ℝ) (hlambda0 : 0 ≤ lambda) (hlambda : lambda ≤ 1 / 2)
    (hplateau : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat u = 1)
    {xi : ℝ} (hxi : |xi| < 1 / 2) :
    secondGaussianMultiplier phiHat mu lambda t nu xi = 0 := by sorry

-- Prove2me | Theorems.hex_1f.hex_fe.Thm_Auto_aux_secondGaussianMultiplier_iteratedDeriv_integrable
-- name    : Auto.aux_secondGaussianMultiplier_iteratedDeriv_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:54:33.192027+00:00
-- url     : https://prove2.me/theorems/1ffe1932-3c69-44e6-97a4-1d14a9d55b93
-- title:
--   Auto: aux second Gaussian Multiplier iterated Deriv integrable
-- statement:
--   For `Auto.secondGaussianEstimate`, the relevant iterated
--    derivative is integrable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13191-L13203
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13191-L13203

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

theorem Auto.aux_secondGaussianMultiplier_iteratedDeriv_integrable (N : ℕ) (phiHat : ℝ → ℂ)
    (mu lambda t nu : ℝ) (hmu : 0 < mu) (hmulambda : mu ≤ lambda)
    (hlambda : lambda ≤ 1 / 2) (ht : Real.sqrt 3 / 2 ≤ t)
    (hplateau : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat u = 1)
    (hphi : ContDiff ℝ N phiHat) (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1) :
    Integrable (iteratedDeriv N (secondGaussianMultiplier phiHat mu lambda t nu)) := by sorry

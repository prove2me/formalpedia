-- Prove2me | Theorems.hex_44.hex_f5.Thm_Auto_aux_secondGaussianMultiplier_pointwise_bound
-- name    : Auto.aux_secondGaussianMultiplier_pointwise_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:54:22.654024+00:00
-- url     : https://prove2.me/theorems/44f52dc8-be5a-5d05-8462-ba88888a0fe3
-- title:
--   Auto: aux second Gaussian Multiplier pointwise bound
-- statement:
--   For `Auto.secondGaussianEstimate`, this is the pointwise
--    derivative bound outside
--   the plateau region.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13251-L13304
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13251-L13304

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

theorem Auto.aux_secondGaussianMultiplier_pointwise_bound (N : ℕ) (c : ℝ) (phiHat : ℝ → ℂ)
    (mu lambda t nu : ℝ) (hc : 0 ≤ c) (hmu : 0 < mu) (hmulambda : mu ≤ lambda)
    (hlambda : lambda ≤ 1 / 2) (ht : Real.sqrt 3 / 2 ≤ t)
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0)
    (hphi : ContDiff ℝ N phiHat)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c)
    (xi : ℝ) (hxi : 1 / 2 ≤ |xi|) :
    ‖iteratedDeriv N (secondGaussianMultiplier phiHat mu lambda t nu) xi‖ ≤
      (2 * c * ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * (2 * Real.pi) ^ l *
        C_gaussianBumpEstimate l * C_faaDiBruno (N - l)) * |xi|⁻¹ ^ 2 := by sorry

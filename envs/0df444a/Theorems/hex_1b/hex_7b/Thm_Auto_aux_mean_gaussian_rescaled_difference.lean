-- Prove2me | Theorems.hex_1b.hex_7b.Thm_Auto_aux_mean_gaussian_rescaled_difference
-- name    : Auto.aux_mean_gaussian_rescaled_difference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:56:30.259234+00:00
-- url     : https://prove2.me/theorems/1b7b3522-d412-4a66-9c1d-516f905f4211
-- title:
--   Auto: aux mean gaussian rescaled difference
-- statement:
--   The rescaled Gaussian-bump component satisfies the normalized mean estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15855-L15873
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15855-L15873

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

theorem Auto.aux_mean_gaussian_rescaled_difference (N : ℕ) (hN : 2 ≤ N)
    (c beta a : ℝ) (phiHat : ℝ → ℂ) (hc : 0 < c)
    (hbeta0 : 0 ≤ beta) (hbeta1 : beta ≤ 1) (ha : 0 < a)
    (hphi : ContDiff ℝ N phiHat)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c)
    (x y : ℝ) :
    ‖FourierTransformInv.fourierInv
        (fun xi : ℝ => gaussianBumpQuotient beta phiHat (a * xi)) (x + y) -
      FourierTransformInv.fourierInv
        (fun xi : ℝ => gaussianBumpQuotient beta phiHat (a * xi)) x‖ ≤
      C_meanValueBumpEstimate N *
        (c * aux_maxUpTo C_gaussianBumpEstimate N) *
        min 1 (2 * Real.pi * a⁻¹ * |y|) *
        (scaledBracketBump N a (x + y) + scaledBracketBump N a x) := by sorry

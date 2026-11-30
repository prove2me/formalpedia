-- Prove2me | Theorems.hex_10.hex_f0.Thm_Auto_aux_mean_second_tilde_base_difference
-- name    : Auto.aux_mean_second_tilde_base_difference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:56:40.318459+00:00
-- url     : https://prove2.me/theorems/10f0efeb-cfcd-43b5-ba98-11fe05f5fbf8
-- title:
--   Auto: aux mean second tilde base difference
-- statement:
--   The normalized second-Gaussian component satisfies the mean-value bump estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15950-L16065
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15950-L16065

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

theorem Auto.aux_mean_second_tilde_base_difference (c : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (phi phiHat : ℝ → ℂ) (hphiW0 : MemW0 phi)
    (hphiHat : phiHat = FourierTransform.fourier phi) (hc : 0 < c)
    (mu lambda t nu : ℝ) (hmu : 0 < mu) (hmulambda : mu ≤ lambda)
    (hlambda : lambda ≤ 1 / 2) (hlambdaEq : lambda = 1 / 2)
    (ht : Real.sqrt 3 / 2 ≤ t) (hnu : nu ∈ Set.Ico (-1 : ℝ) 0)
    (hplateau : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat u = 1)
    (hphi : ContDiff ℝ N phiHat) (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c)
    (x y : ℝ) :
    ‖FourierTransformInv.fourierInv
        (fun xi : ℝ => secondGaussianMultiplier phiHat mu lambda t nu (2 * xi)) (x + y) -
      FourierTransformInv.fourierInv
        (fun xi : ℝ => secondGaussianMultiplier phiHat mu lambda t nu (2 * xi)) x‖ ≤
      C_meanValueBumpEstimate N *
        (c * aux_maxUpTo (fun l => (2 : ℝ) ^ l * C_secondGaussianEstimate l) N) *
        min 1 (2 * Real.pi * |y|) *
          (bracketBump (x + y) ^ N + bracketBump x ^ N) := by sorry

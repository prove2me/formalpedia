-- Prove2me | Theorems.hex_35.hex_fa.Thm_Auto_aux_secondGaussianMultiplier_contDiff
-- name    : Auto.aux_secondGaussianMultiplier_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:22:56.079817+00:00
-- url     : https://prove2.me/theorems/35fa40ef-4f81-5117-b6ad-f612cd53a1f7
-- title:
--   Auto: aux second Gaussian Multiplier cont Diff
-- statement:
--   For `Auto.secondGaussianEstimate`, the multiplier is smooth
--    despite the apparent
--   singularity at the origin, because its first factor vanishes on a neighborhood there.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13143-L13163
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13143-L13163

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

theorem Auto.aux_secondGaussianMultiplier_contDiff (N : ℕ) (phiHat : ℝ → ℂ) (mu lambda t nu : ℝ)
    (hmu : 0 < mu) (hmulambda : mu ≤ lambda) (hlambda : lambda ≤ 1 / 2)
    (ht : Real.sqrt 3 / 2 ≤ t)
    (hplateau : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat u = 1)
    (hphi : ContDiff ℝ N phiHat) :
    ContDiff ℝ N (secondGaussianMultiplier phiHat mu lambda t nu) := by sorry

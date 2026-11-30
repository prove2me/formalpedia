-- Prove2me | Theorems.hex_16.hex_65.Thm_Auto_constantGaussianBumpEstimate
-- name    : Auto.constantGaussianBumpEstimate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:50:10.215243+00:00
-- url     : https://prove2.me/theorems/16658941-a501-42a0-8264-43944235d3eb
-- title:
--   Auto: constant Gaussian Bump Estimate
-- statement:
--   **Lemma (constant $C_{\text{L:gaussian-bump-estimate},N}$).**
--
--   For every $N\in\mathbb{N}$,
--
--   $$
--   C_{\text{L:gaussian-bump-estimate},N}\le2^{8(N+1)^2}.
--   $$
--
--   For $0\le N\le3$,
--
--   $$
--   C_{\text{L:gaussian-bump-estimate},0}<81,\qquad
--   C_{\text{L:gaussian-bump-estimate},1}<95,\qquad
--   C_{\text{L:gaussian-bump-estimate},2}<124,\qquad
--   C_{\text{L:gaussian-bump-estimate},3}<176.
--   $$
--
--   See also `Auto.gaussianBumpEstimate`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11201-L11209
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11201-L11209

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

theorem Auto.constantGaussianBumpEstimate (N : ℕ) :
    C_gaussianBumpEstimate N ≤ (2 : ℝ) ^ (8 * (N + 1) ^ 2) ∧
      C_gaussianBumpEstimate 0 < 81 ∧ C_gaussianBumpEstimate 1 < 95 ∧
        C_gaussianBumpEstimate 2 < 124 ∧ C_gaussianBumpEstimate 3 < 176 := by sorry

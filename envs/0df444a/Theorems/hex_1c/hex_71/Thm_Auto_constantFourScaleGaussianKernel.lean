-- Prove2me | Theorems.hex_1c.hex_71.Thm_Auto_constantFourScaleGaussianKernel
-- name    : Auto.constantFourScaleGaussianKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:21:38.542881+00:00
-- url     : https://prove2.me/theorems/1c717c40-b3e4-5aa4-ae8b-7ed800ab2aef
-- title:
--   Auto: constant Four Scale Gaussian Kernel
-- statement:
--   **Lemma (constant $C_{\text{four scale Gaussian kernel estimate},N}$).**
--
--   For every $N\in\mathbb{N}$,
--
--   $$
--   C_{\text{four scale Gaussian kernel estimate},N}\le2^{25(N+1)^3}.
--   $$
--
--   Moreover,
--
--   $$
--   C_{\text{four scale Gaussian kernel estimate},2}<2^{40},
--   \qquad
--   C_{\text{four scale Gaussian kernel estimate},3}<2^{63}.
--   $$
--
--   See also `Auto.fourScaleGaussianKernel`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15684-L15690
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15684-L15690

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

theorem Auto.constantFourScaleGaussianKernel :
    (∀ N : ℕ, C_fourScaleGaussianKernel N ≤ (2 : ℝ) ^ (25 * (N + 1) ^ 3)) ∧
      C_fourScaleGaussianKernel 2 < (2 : ℝ) ^ 40 ∧
        C_fourScaleGaussianKernel 3 < (2 : ℝ) ^ 63 := by sorry

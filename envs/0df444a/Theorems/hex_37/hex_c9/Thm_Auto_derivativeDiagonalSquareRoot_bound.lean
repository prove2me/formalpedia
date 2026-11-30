-- Prove2me | Theorems.hex_37.hex_c9.Thm_Auto_derivativeDiagonalSquareRoot_bound
-- name    : Auto.derivativeDiagonalSquareRoot_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:29.926608+00:00
-- url     : https://prove2.me/theorems/37c934f5-d560-4dcf-ac30-b4d5b7110746
-- title:
--   Auto: derivative Diagonal Square Root bound
-- statement:
--   **Proposition (derivative of diagonal square root).**
--
--   Let $t_0,t_1,s$ be as in Proposition `Auto.diagonalSquareRoot`.
--   Then for all $N\in\mathbb{N}$ with $N\ge1$ and all $x\in\mathbb{R}$:
--
--   $$
--   |s'(x)|\le  C_{\text{derivative of diagonal square root},N} ( t_0^{-1}
--       \left\langle x\right\rangle^N_{(t_0)}+ t_1^{-1}\left\langle x\right\rangle^2_{(t_1)}),
--   $$
--
--   where
--   $C_{\text{derivative of diagonal square root},N}
--   =
--   2\max\bigl(
--   C_{\text{Gaussian bump decay},1,N},
--   C_{\text{Gaussian bump decay},0,2}
--   C_{\text{Gaussian bump decay},1,2}
--   C_{\text{two bump estimate},2,2}
--   \bigr).$
--
--   See also `Auto.derivativeDiagonalSquareRoot_differentiable`,
--   `Auto.gaussianBumpDecay`,
--   `Auto.twoBumpEstimate`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9627-L9769
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9627-L9769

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

theorem Auto.derivativeDiagonalSquareRoot_bound (N : ℕ) (_hN : 1 ≤ N) {t₀ t₁ : ℝ}
    (ht : 0 < 2 * t₀) (hscale : 2 * t₀ ≤ t₁) (x : ℝ) :
    |deriv (diagonalSquareRoot t₀ t₁) x| ≤
      C_derivativeDiagonalSquareRoot N *
        (t₀⁻¹ * scaledBracketBump N t₀ x + t₁⁻¹ * scaledBracketBump 2 t₁ x) := by sorry

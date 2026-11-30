-- Prove2me | Theorems.hex_21.hex_74.Thm_Auto_meanValueBumpEstimate
-- name    : Auto.meanValueBumpEstimate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:36.276104+00:00
-- url     : https://prove2.me/theorems/2174994b-1fbf-54e9-ab81-dd8cfdb33967
-- title:
--   Auto: mean Value Bump Estimate
-- statement:
--   **Proposition (mean value bump estimate).**
--
--   Let $N\in\mathbb N$ with $N\ge1$ and let $\rho$ be a $W_0(1)$ function with
--   $\widehat{\rho}$ supported in $[-1,1]$ and $\widehat{\rho}$ being $N$ times continuously
--   differentiable.
--
--   Then for all $x,y\in\mathbb{R}$
--
--   $$
--   |\rho(x+y)-\rho(x)| \le C_{\text{mean value bump estimate},N}\max_{0\le \nu\le
--   N}\|(2\pi)^{-\nu}\widehat{\rho}^{(\nu)}\|_\infty \min(1, 2\pi |y|) (\langle x+y\rangle^N + \langle
--   x\rangle^N).
--   $$
--
--   where
--
--   $$
--   C_{\text{mean value bump estimate},N}=2^N\max(2,(1+(2\pi)^{-1})^N).
--   $$
--
--   See also `Auto.meanValueBumpEstimate`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L5941-L6182
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L5941-L6182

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

theorem Auto.meanValueBumpEstimate (N : ℕ) (hN : 1 ≤ N) (rho rhoHat : ℝ → ℂ)
    (_hrhoW0 : MemW0 rho) (hrhoInv : rho = FourierTransformInv.fourierInv rhoHat)
    (hsupp : tsupport rhoHat ⊆ Set.Icc (-1) 1) (hrhoHat : ContDiff ℝ N rhoHat)
    (x y : ℝ) :
    ‖rho (x + y) - rho x‖ ≤
      C_meanValueBumpEstimate N *
        aux_maxUpTo
          (fun nu => (2 * Real.pi)⁻¹ ^ nu *
            sSup (Set.range fun xi : ℝ => ‖iteratedDeriv nu rhoHat xi‖)) N *
        min 1 (2 * Real.pi * |y|) *
        (bracketBump (x + y) ^ N + bracketBump x ^ N) := by sorry

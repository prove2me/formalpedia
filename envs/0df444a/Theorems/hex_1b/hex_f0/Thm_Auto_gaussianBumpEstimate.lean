-- Prove2me | Theorems.hex_1b.hex_f0.Thm_Auto_gaussianBumpEstimate
-- name    : Auto.gaussianBumpEstimate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:33:42.516131+00:00
-- url     : https://prove2.me/theorems/1bf0b47d-e6c3-5c77-a94b-d3ea4331d7f3
-- title:
--   Auto: gaussian Bump Estimate
-- statement:
--   **Lemma.**
--
--   Let $c>0$, $N \in \mathbb N$ and assume that $\phi$ is a $W_0(\mathbb{R})$ function such that
--   $\widehat{\phi}$ is supported in $[-1,1]$, $\widehat{\phi}$ is $N$ times continuously differentiable
--   and $\max_{0\leq m \leq N} \|\widehat{\phi}^{(m)}\|_{\infty} \leq c$.
--   For $\mu \in (0,1]$ and $\xi \in \mathbb{R}$, we define
--
--   $$
--   Q(\xi)=(\mathfrak{g}(\mu\xi))^{-1}\widehat{\phi}(\xi).
--   $$
--
--   Then $Q$ is $N$ times continously differentiable and
--
--   $$
--   \|(2\pi)^{-N}Q^{(N)}\|_{\infty} \leq c C_{\text{L:gaussian-bump-estimate},N},
--   $$
--
--   where $C_{\text{L:gaussian-bump-estimate},N}= (2\pi)^{-N}\sum_{l=0}^N \binom{N}{l}
--   C_{\text{L:gaussian-estimate},l}$.
--
--   See also `Auto.gaussianBumpEstimate`,
--   `Auto.gaussianEstimate`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10865-L10877
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10865-L10877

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

theorem Auto.gaussianBumpEstimate (c : ℝ) (N : ℕ) (phiHat : ℝ → ℂ)
    (hc : 0 < c) (mu : ℝ) (hmu : 0 < mu) (hmuOne : mu ≤ 1)
    (hphi : ContDiff ℝ N phiHat)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c) :
    ContDiff ℝ N (gaussianBumpQuotient mu phiHat) ∧
    eLpNorm (fun xi : ℝ => ((2 * Real.pi)⁻¹ : ℝ) ^ N •
      iteratedDeriv N (gaussianBumpQuotient mu phiHat) xi) ⊤ volume ≤
      ENNReal.ofReal (c * C_gaussianBumpEstimate N) := by sorry

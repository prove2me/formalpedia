-- Prove2me | Theorems.hex_39.hex_a5.Thm_Auto_secondGaussianEstimate
-- name    : Auto.secondGaussianEstimate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:54:50.386918+00:00
-- url     : https://prove2.me/theorems/39a59d12-5116-4548-abd2-656c09311fb4
-- title:
--   Auto: second Gaussian Estimate
-- statement:
--   **Lemma.**
--
--   Let $c>0$, $N\in \mathbb N$ and assume that $\phi$ is a $W_0(\mathbb{R})$ function such that
--   $\widehat{\phi}$ is supported in $[-1,1]$ and equal to $1$ on $[-1/2,1/2]$ and $\widehat{\phi}$ is
--   $N$ times continuously differentiable and $\max_{0\leq m \leq N} \|\widehat{\phi}^{(m)}\|_{\infty}
--   \leq c$.
--   Assume that $0<\mu \leq \lambda \leq 1/2$, $t\geq \sqrt{3}/2$ and $\nu \in [-1,0)$. For $\xi \in
--   \mathbb{R}$, we define
--
--   $$
--   R(\xi)=(\mathfrak{g}(\mu\xi))^{-1} \left(\widehat{\phi}(\lambda\xi)-\widehat{\phi}(\xi) \right)
--   \left((1-\mathfrak{g}(t\xi))^{\nu}
--   -1\right).
--   $$
--
--   Then $R$ is $N$ times continuously differentiable and
--
--   $$
--   (2\pi)^{-N} \max(\|R^{(N)}\|_1,\|R^{(N)}\|_\infty) \leq cC_{\text{L:second-gaussian-estimate},N},
--   $$
--
--   where $C_{\text{L:second-gaussian-estimate},N}=8\sum_{l=0}^N \binom{N}{l} (2\pi)^{l-N}
--   C_{\text{L:gaussian-bump-estimate},l} C_{\text{L:faa-di-bruno},N-l}$.
--
--   See also `Auto.secondGaussianEstimate`,
--   `Auto.gaussianBumpEstimate`,
--   `Auto.faaDiBruno`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13723-L13746
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13723-L13746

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

theorem Auto.secondGaussianEstimate (c : ℝ) (N : ℕ) (phi phiHat : ℝ → ℂ)
    (_hphiW0 : MemW0 phi) (_hphiHat : phiHat = FourierTransform.fourier phi)
    (hc : 0 < c) (mu lambda t nu : ℝ) (hmu : 0 < mu) (hmulambda : mu ≤ lambda)
    (hlambda : lambda ≤ 1 / 2) (ht : Real.sqrt 3 / 2 ≤ t)
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0)
    (hplateau : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat u = 1)
    (hphi : ContDiff ℝ N phiHat)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c) :
    ContDiff ℝ N (secondGaussianMultiplier phiHat mu lambda t nu) ∧
      ((2 * Real.pi)⁻¹ : ℝ) ^ N *
        max (∫ xi : ℝ, ‖iteratedDeriv N (secondGaussianMultiplier phiHat mu lambda t nu) xi‖)
          (sSup (Set.range fun xi : ℝ =>
            ‖iteratedDeriv N (secondGaussianMultiplier phiHat mu lambda t nu) xi‖)) ≤
      c * C_secondGaussianEstimate N := by sorry

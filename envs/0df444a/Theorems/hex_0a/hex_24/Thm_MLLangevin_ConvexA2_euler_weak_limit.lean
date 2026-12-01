-- Prove2me | Theorems.hex_0a.hex_24.Thm_MLLangevin_ConvexA2_euler_weak_limit
-- name    : MLLangevin.ConvexA2.euler_weak_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:07:07.207605+00:00
-- url     : https://prove2.me/theorems/0a24ff16-60c2-5977-b868-67f9ad9644ca
-- title:
--   Euler scheme: $\mathbb E f(\bar X^h_n)\to\ell_h$ geometrically
-- statement:
--   Weak convergence of the Euler scheme to its long-time limit, with a geometric rate.
--
--   Let $b:\mathbb R^d\to\mathbb R^d$ be $L$-Lipschitz and strongly monotone with constant $\alpha$, i.e. $\langle b(y)-b(x),y-x\rangle\le-\alpha|x-y|^2$, where $0<\alpha\le L$. Let $0<h\le\alpha/(2L^2)$. Let $(\bar X_n)$ be the Euler scheme with step $h$ started at $x_0$:
--   $$\bar X_{n+1}=\bar X_n+h\,b(\bar X_n)+\sigma\zeta_n,\qquad (\zeta_n)\ \text{i.i.d.}\ \mathcal N(0,hI_d).$$
--   Let $f$ be $K$-Lipschitz. Then the limit $\ell_h=\lim_{n\to\infty}\mathbb E f(\bar X_n)$ exists, and for every $n\ge0$
--   $$\bigl|\mathbb E f(\bar X_n)-\ell_h\bigr|\le K\,\bigl(1-2\alpha h+h^2L^2\bigr)^{n/2}\sqrt{|b(x_0)|^2\Bigl(\frac1{L^2}+\frac2{\alpha^2}\Bigr)+\frac{2\sigma^2d}{\alpha}}.$$
--
--   This quantifies the ergodicity hypothesis $(\mathbf H_1)$ of the source for the Euler scheme, with the sharp synchronous-coupling rate: one step contracts distances by $\sqrt{1-2\alpha h+h^2L^2}\le e^{-(\alpha-hL^2/2)h}$. The limit $\ell_h$ plays the role of $\pi^\gamma(f)$ in the bias analysis of the multilevel estimator.
--
--   **Formalization Note** The noise is `noiseLaw d h` $=\mathcal N(0,hI_d)^{\otimes\mathbb N}$, the scheme is `eulerSeq`, and $(1-2\alpha h+h^2L^2)^{n/2}$ is written `Real.sqrt (1 - 2αh + h²L²) ^ n`.
-- source:
--   Egéa–Panloup, Multilevel-Langevin pathwise average for Gibbs approximation, arXiv:2109.07753v2, Lemma 5.1 (iii), p. 29 (hypothesis (H1) for the Euler scheme; moments (47), p. 28)

import Mathlib
import Definitions.hex_9f.hex_cb.Def_MLLangevin_ConvexA2_Canonical
import Definitions.hex_bb.hex_2d.Def_MLLangevin_ConvexA1_Setting

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

namespace MLLangevin.ConvexA2

theorem euler_weak_limit {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}
    (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : MLLangevin.ConvexA1.CondC b α) (hα : 0 < α) (hαL : α ≤ L) (hh : 0 < h)
    (hhα : h ≤ α / (2 * L ^ 2)) {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x₀ : SDEState d) :
    ∃ ℓ : ℝ, ∀ k : ℕ, |∫ z, f (eulerSeq b σ h x₀ z k) ∂noiseLaw d h - ℓ|
      ≤ K * Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ k
          * Real.sqrt (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α) := by sorry

end MLLangevin.ConvexA2

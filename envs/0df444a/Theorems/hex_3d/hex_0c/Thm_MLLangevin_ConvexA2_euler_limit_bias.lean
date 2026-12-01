-- Prove2me | Theorems.hex_3d.hex_0c.Thm_MLLangevin_ConvexA2_euler_limit_bias
-- name    : MLLangevin.ConvexA2.euler_limit_bias
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:03:59.59986+00:00
-- url     : https://prove2.me/theorems/3d0caa07-f753-5a59-8e7c-62f2370d231a
-- title:
--   Bias of the Euler weak limit: $|\ell_h-\pi(f)|\le 2[f]_1 h\lambda\sqrt{5\Upsilon_2^2}$
-- statement:
--   This result bounds the distance between the long-time weak limit of the Euler scheme and the invariant law of the diffusion. It plays the role of $(\mathrm H_3)$ with $\delta=1$ in the source (Proposition 5.2 for $\mathfrak a = 2$). It is stated without invoking any invariant law of the scheme.
--
--   **Setting.**
--
--   - $b:\mathbb R^d\to\mathbb R^d$ is $L$-Lipschitz, $C^2$ with bounded derivatives, and satisfies $(\mathcal C_\alpha)$ with $0<\alpha\le\min(L,1)$. Let $\sigma>0$.
--   - $W$ is a standard $d$-dimensional Brownian motion on $(\Omega,\mathcal F,\mathbb P)$.
--   - For every $x$, $X^x$ solves $X^x_t=x+\int_0^t b(X^x_s)\,ds+\sigma W_t$ pathwise, with continuous paths.
--   - $\pi$ is a probability measure that is invariant for this diffusion: $\int\mathbb P(X^x_t\in A)\,\pi(dx)=\pi(A)$ for all $t$ and Borel $A$.
--   - $f$ is $K$-Lipschitz and $\pi$-integrable.
--
--   Let $0<h\le\min(\alpha/(2L^2),1/2)$. Let $\bar X^{h,x_0}_n$ be the Euler scheme with step $h$ started at $x_0$, driven by i.i.d. $\mathcal N(0,hI_d)$ increments. Suppose
--   $$\ell=\lim_{n\to\infty}\mathbb E\big[f(\bar X^{h,x_0}_n)\big].$$
--   Then
--   $$\big|\ell-\pi(f)\big|\le 2K\,h\,\frac{L^2}{\alpha}\,\sqrt{5\,\Upsilon_2^2(x_0)}.$$
--   Here $\Upsilon_2^2(x_0)$ is the constant of (19) in the source.
--
--   **Role.** Combined with the geometric convergence of $\mathbb E f(\bar X^{h}_n)$ to $\ell_h$, this bounds the bias of the finest level of the multilevel estimator by $O([f]_1\gamma_R)$. That is the bias part of the proof of Theorem 2.3.
--
--   **Formalization Note.** The Euler means are computed on the canonical noise space (`eulerSeq` under `noiseLaw d h`). The limit $\ell$ is passed as a hypothesis; it exists by the platform theorem `euler_weak_limit`.
-- source:
--   M. Egéa and F. Panloup, Multilevel-Langevin pathwise average for Gibbs approximation, arXiv:2109.07753v2, Section 5.3, Proposition 5.2 (H3 with delta = 1 for a = 2), via Proposition 5.1(ii)-(iii) (strong error of the Euler scheme) and the contraction of the diffusion

import Mathlib
import Definitions.hex_9f.hex_cb.Def_MLLangevin_ConvexA2_Canonical
import Definitions.hex_cb.hex_39.Def_MLLangevin_ConvexA2_DriftNorms
import Definitions.hex_0f.hex_4c.Def_MLLangevin_ConvexA2_Setting

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

namespace MLLangevin.ConvexA2

theorem euler_limit_bias {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → SDEState d) (hW : IsStandardBrownian P W)
    {b : SDEState d → SDEState d} {L α σ h : ℝ}
    (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : MLLangevin.ConvexA1.CondC b α)
    (hα : 0 < α) (hαL : α ≤ L) (hα1 : α ≤ 1) (hb2 : C2Bounded b) (hσ : 0 < σ)
    (hh : 0 < h) (hhα : h ≤ α / (2 * L ^ 2)) (hh1 : h ≤ 1 / 2)
    (Xs : SDEState d → ℝ≥0 → Ω → SDEState d) (hXs : ∀ x, IsAddSolution b σ W x (Xs x))
    (π : Measure (SDEState d)) [IsProbabilityMeasure π] (hinv : IsInvDiffusion P Xs π)
    {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (hfi : Integrable f π)
    (x₀ : SDEState d) (ℓ : ℝ)
    (hℓ : Filter.Tendsto (fun n => ∫ z, f (eulerSeq b σ h x₀ z n) ∂noiseLaw d h) Filter.atTop
      (nhds ℓ)) :
    |ℓ - ∫ x, f x ∂π| ≤ K * (2 * (h * ((L ^ 2 / α) * Real.sqrt (5 * Upsilon2Sq b σ α L x₀)))) := by sorry

end MLLangevin.ConvexA2

-- Prove2me | Theorems.hex_45.hex_95.Thm_MLLangevin_ConvexA1_euler_bias_pi_a1
-- name    : MLLangevin.ConvexA1.euler_bias_pi_a1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:04:58.822583+00:00
-- url     : https://prove2.me/theorems/45959dc4-b34f-5434-b373-b298a327d478
-- title:
--   Euler bias against the invariant law: $|\mathbb E f(\bar X^{h}_{nh})-\pi(f)|\le K(q_h^nM_0+4c\sqrt h)$
-- statement:
--   Bias of the Euler scheme with respect to the invariant law of the diffusion, under strong contractivity (case $\mathfrak a=1$, $\delta=\frac12$).
--
--   Let $W$ be a standard $d$-dimensional Brownian motion, $b$ an $L$-Lipschitz drift satisfying $(\mathbf C_\alpha)$ with $0<\alpha\le L$, and $\sigma\in\mathbb R$. For every $x$ let $X^x$ be a pathwise solution, with continuous paths, of $X^x_t=x+\int_0^tb(X^x_s)ds+\sigma W_t$, and let $\pi$ be a probability measure invariant for this diffusion: $\int\mathbb P(X^x_t\in A)\,\pi(dx)=\pi(A)$. Let $f$ be $K$-Lipschitz and $\pi$-integrable, $x_0\in\mathbb R^d$ and $h\in(0,\frac{\alpha}{2L^2}]$. Denote by $\bar X^{h,x_0}_{nh}$ the Euler scheme with step $h$, written on the canonical space of i.i.d. $\mathcal N(0,hI_d)$ increments. Then for every $n\ge0$,
--   $$\big|\mathbb E f(\bar X^{h,x_0}_{nh})-\pi(f)\big|\le K\Big(q_h^{\,n}M_0(x_0)+4c(x_0)\sqrt h\Big),$$
--   where
--   $$q_h=\sqrt{1-2\alpha h+h^2L^2},\qquad M_0(x_0)^2=|b(x_0)|^2\Big(\frac1{L^2}+\frac2{\alpha^2}\Big)+\frac{2\sigma^2d}{\alpha},\qquad c(x_0)^2=\frac32\Big(\frac{L^2}{\alpha^3}|b(x_0)|^2+\frac{L^2\sigma^2d}{\alpha^2}\Big).$$
--
--   The first term is the long-time (transient) error of the scheme and the second the discretization bias of order $\sqrt h$; letting $n\to\infty$ recovers $|\ell_h-\pi(f)|\le4Kc(x_0)\sqrt h$ for the limit $\ell_h=\lim_n\mathbb E f(\bar X^h_{nh})$, which is the content of (H₃) with $\delta=\frac12$ (Proposition 5.2) without using the invariant law of the scheme.
--
--   **Formalization Note** The left-hand side is written on the canonical noise space `noiseLaw d h`; it equals $\mathbb E f(\bar X^{h,x_0}_{nh})$ for any Brownian motion by the published law of the grid increments. The invariant law $\pi$ is only assumed invariant through the transition probabilities `IsInvDiffusion`; its first moment is a consequence.
-- source:
--   Egéa–Panloup, arXiv:2109.07753v2, Proposition 5.2 (𝔞=1, δ=1/2), p. 35, and (H₁)–(H₃) of §2.3, pp. 6–7; with universal constants

import Mathlib
import Definitions.hex_bb.hex_2d.Def_MLLangevin_ConvexA1_Setting
import Definitions.hex_9f.hex_cb.Def_MLLangevin_ConvexA2_Canonical

open MeasureTheory ProbabilityTheory EthierKurtz
open scoped ENNReal NNReal

namespace MLLangevin.ConvexA1
open MLLangevin.ConvexA2

theorem euler_bias_pi_a1 {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) (L α σ : ℝ) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : CondC b α) (hα : 0 < α) (hαL : α ≤ L)
    (Xsol : SDEState d → ℝ≥0 → Ω → SDEState d) (hX : ∀ x, IsAddSolution b σ W x (Xsol x))
    (π : Measure (SDEState d)) [IsProbabilityMeasure π] (hπ : IsInvDiffusion P Xsol π)
    {f : SDEState d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (hfπ : Integrable f π)
    (x₀ : SDEState d) (h : ℝ) (hh : 0 < h) (hhα : h ≤ α / (2 * L ^ 2)) (n : ℕ) :
    |∫ z, f (eulerSeq b σ h x₀ z n) ∂noiseLaw d h - ∫ y, f y ∂π|
      ≤ K * (Real.sqrt (1 - 2 * α * h + h ^ 2 * L ^ 2) ^ n
          * Real.sqrt (‖b x₀‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)
        + 4 * Real.sqrt (3 / 2 * (L ^ 2 * α⁻¹ ^ 3 * ‖b x₀‖ ^ 2
          + L ^ 2 * σ ^ 2 * α⁻¹ ^ 2 * (d : ℝ))) * Real.sqrt h) := by sorry

end MLLangevin.ConvexA1

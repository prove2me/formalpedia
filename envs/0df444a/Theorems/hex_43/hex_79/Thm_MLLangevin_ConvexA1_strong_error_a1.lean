-- Prove2me | Theorems.hex_43.hex_79.Thm_MLLangevin_ConvexA1_strong_error_a1
-- name    : MLLangevin.ConvexA1.strong_error_a1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:45:43.192162+00:00
-- url     : https://prove2.me/theorems/4379edaa-b98a-57d7-a5b8-ec8d03995601
-- title:
--   Uniform strong error $\|X^x_{nh}-\bar X^{h,x}_{nh}\|_2\le 4c(x)\sqrt h$ under $(\mathbf C_\alpha)$
-- statement:
--   Uniform-in-time strong error of the Euler scheme for a strongly contractive additive diffusion (a version of Proposition 5.1 (i) with universal constants).
--
--   Let $W$ be a standard $d$-dimensional Brownian motion, let $b:\mathbb R^d\to\mathbb R^d$ be $L$-Lipschitz and satisfy $(\mathbf C_\alpha)$, $\langle b(y)-b(x),y-x\rangle\le-\alpha|x-y|^2$, with $0<\alpha\le L$, and let $\sigma\in\mathbb R$. Let $X^x$ be a pathwise solution, with continuous paths, of
--   $$X^x_t=x+\int_0^t b(X^x_s)\,ds+\sigma W_t ,$$
--   and let $\bar X^{h,x}$ be the Euler scheme with step $h$ driven by $W$. Then for every $h\in(0,\frac{\alpha}{2L^2}]$ and every $n\ge0$,
--   $$\big\|X^x_{nh}-\bar X^{h,x}_{nh}\big\|_2\le 4\,c(x)\sqrt h,\qquad c(x)^2=\frac32\Big(\frac{L^2}{\alpha^3}|b(x)|^2+\frac{L^2\sigma^2 d}{\alpha^2}\Big).$$
--
--   The bound is uniform in $n$; it is the key input for comparing the long-time behaviour of the Euler scheme with that of the diffusion (bias of the invariant measure, assumption (H₃)).
--
--   **Formalization Note** The $L^2$ norm is `eLpNorm … 2` with values in $[0,\infty]$. No measurability of $X$ is assumed; it is a consequence of the proof.
-- source:
--   Egéa–Panloup, arXiv:2109.07753v2, Proposition 5.1 (i), pp. 32–33 (same statement with a universal constant in place of β₁(x)); proof via (H₂) with 𝔞=1, Proposition 5.1 (iii), p. 33

import Mathlib
import Definitions.hex_bb.hex_2d.Def_MLLangevin_ConvexA1_Setting

open MeasureTheory ProbabilityTheory EthierKurtz
open scoped ENNReal NNReal

namespace MLLangevin.ConvexA1

theorem strong_error_a1 {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W)
    (b : SDEState d → SDEState d) (L α σ : ℝ) (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (hC : CondC b α) (hα : 0 < α) (hαL : α ≤ L)
    (x : SDEState d) (X : ℝ≥0 → Ω → SDEState d) (hX : IsAddSolution b σ W x X)
    (h : ℝ) (hh : 0 < h) (hhα : h ≤ α / (2 * L ^ 2)) (n : ℕ) :
    eLpNorm (fun ω => X (gridTime n h) ω - eulerChain b σ h x W n ω) 2 P
      ≤ ENNReal.ofReal (4 * Real.sqrt (3 / 2 * (L ^ 2 * α⁻¹ ^ 3 * ‖b x‖ ^ 2
          + L ^ 2 * σ ^ 2 * α⁻¹ ^ 2 * (d : ℝ))) * Real.sqrt h) := by sorry

end MLLangevin.ConvexA1

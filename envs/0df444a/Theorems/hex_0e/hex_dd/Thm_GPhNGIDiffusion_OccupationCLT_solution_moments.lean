-- Prove2me | Theorems.hex_0e.hex_dd.Thm_GPhNGIDiffusion_OccupationCLT_solution_moments
-- name    : GPhNGIDiffusion.OccupationCLT.solution_moments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:49:35.626754+00:00
-- url     : https://prove2.me/theorems/0edd4564-165a-540d-8dc3-cbee1e084580
-- title:
--   Moment bound $\mathbb E|X^x_t|^m\le e^{Ct}(|x|^m+1)$ for linear-growth drifts
-- statement:
--   Let $B$ be a standard $d$-dimensional Brownian motion on a probability space $(\Omega,\mathcal F,\mathbb P)$, let $\sigma$ be a $d\times d$ matrix, and let $b:\mathbb R^d\to\mathbb R^d$ have linear growth: there are constants $a,L\ge0$ with
--   $$\|b(y)\|\le a+L\|y\|\qquad (y\in\mathbb R^d).$$
--   Let $X$ be a pathwise solution of $\mathrm dX_t=b(X_t)\,\mathrm dt+\sigma\,\mathrm dB_t$, i.e. for every starting point $x$ and every $\omega$ the path $t\mapsto X^x_t(\omega)$ is continuous and
--   $$X^x_t=x+\int_0^t b(X^x_s)\,\mathrm ds+\sigma B_t\qquad(t\ge0).$$
--
--   Then for every integer $m\ge2$ there is a constant $C>0$ (depending on $a$, $L$, $\sigma$, $d$ and $m$ only) such that for all $x\in\mathbb R^d$ and $t\ge0$
--   $$\mathbb E\,|X^x_t|^m\le e^{Ct}\big(|x|^m+1\big).$$
--
--   This is the moment estimate (3.5) of Lemma 3.4, stated for an arbitrary drift of linear growth so that it applies to the drift $g$ of (1.1) and to each mollified drift $g_\varepsilon$ alike. It supplies the integrability needed whenever expectations of polynomially growing functionals of $X^x_t$ are taken, e.g. in Proposition 3.7.
--
--   **Formalization Note** The moment is written as a lower Lebesgue integral of $\|X^x_t\|_e^m$ in $[0,\infty]$, so no integrability hypothesis is needed to state it.
-- source:
--   Jin, Pang, Xu, Xu, arXiv:2209.07361v1, p. 13, Lemma 3.4, eq. (3.5) (moment bound for X^x and X^{eps,x}); here for a general linear-growth drift

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GPhNGIDiffusion.OccupationCLT

/-- Moment bound (3.5) of Lemma 3.4 (p. 13) for a general pathwise solution: if `b` has linear
growth `‖b(y)‖ ≤ a + L‖y‖` and `X^x_t = x + ∫₀ᵗ b(X^x_s) ds + σB_t` with `B` a standard Brownian
motion, then for every integer `m ≥ 2` there is `C > 0` with `E|X^x_t|^m ≤ e^{Ct}(|x|^m + 1)`
for all `x` and `t ≥ 0`. -/
theorem solution_moments {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → E d) (hB : EthierKurtz.IsStandardBrownian P B)
    (b : E d → E d) (a L : ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L) (hb : ∀ y, ‖b y‖ ≤ a + L * ‖y‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (X : E d → ℝ≥0 → Ω → E d) (hX : IsSolution b σ B X)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : E d) (t : ℝ≥0),
      ∫⁻ ω, ‖X x t ω‖ₑ ^ m ∂P ≤ ENNReal.ofReal (Real.exp (C * t) * (‖x‖ ^ m + 1)) := by sorry

end GPhNGIDiffusion.OccupationCLT

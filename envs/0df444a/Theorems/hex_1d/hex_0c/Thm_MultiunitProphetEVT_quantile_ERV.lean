-- Prove2me | Theorems.hex_1d.hex_0c.Thm_MultiunitProphetEVT_quantile_ERV
-- name    : MultiunitProphetEVT.quantile_ERV
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:07:53.746849+00:00
-- url     : https://prove2.me/theorems/1d0c6a34-0558-5f5f-997e-4f481406f398
-- title:
--   Extreme value condition implies extended regular variation of $U$
-- statement:
--   Let $F$ be a distribution function on $\mathbb R$ that satisfies the extreme value condition: there are constants $a_n>0$ and $b_n$ such that
--
--   $$F^n(a_nx+b_n)\longrightarrow G_\gamma(x)=\exp\big(-(1+\gamma x)^{-1/\gamma}\big)\qquad(n\to\infty)$$
--
--   for every continuity point $x$ of $G_\gamma$ (with $G_0(x)=\exp(-e^{-x})$). Let $U(t)=F^{\leftarrow}(1-1/t)$ be the tail quantile function. Then there is a positive function $a$ such that, for every $y>0$,
--
--   $$\lim_{t\to\infty}\frac{U(ty)-U(t)}{a(t)}=D_\gamma(y):=\begin{cases}\dfrac{y^\gamma-1}{\gamma},&\gamma\neq0,\\[1ex]\log y,&\gamma=0.\end{cases}$$
--
--   This is the implication (1) $\Rightarrow$ (2) of de Haan and Ferreira's Theorem 1.1.6, the quantile form of the extreme value condition. Every regular-variation statement about $U$ used in the paper (for instance $U\in RV_\gamma$ when $\gamma>0$, Corollary 1.2.10 of the same book, cited on p. 13 of the paper) is derived from it.
--
--   **Formalization Note.** The variable $t$ ranges over the reals, $U$ is `U μ`, and the limit is written with an `if` on $\gamma=0$. The function $a$ may be taken as $a(t)=a_{\lfloor t\rfloor}$.
-- source:
--   L. de Haan and A. Ferreira, Extreme Value Theory: An Introduction, Springer, 2006, Theorem 1.1.6, implication (1) ⇒ (2), eq. (1.1.20), p. 10; used in Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, proof of Proposition 6.3, p. 13 (PDF 13), via [26].

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

theorem quantile_ERV (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    ∃ a : ℝ → ℝ, (∀ t : ℝ, 0 < a t) ∧ ∀ y : ℝ, 0 < y →
      Tendsto (fun t : ℝ => (U μ (t * y) - U μ t) / a t) atTop
        (nhds (if γ = 0 then Real.log y else (y ^ γ - 1) / γ)) := by sorry

end MultiunitProphetEVT

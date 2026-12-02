-- Prove2me | Theorems.hex_42.hex_9f.Thm_GPhNGIDiffusion_OccupationCLT_markov_property
-- name    : GPhNGIDiffusion.OccupationCLT.markov_property
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:03:01.152426+00:00
-- url     : https://prove2.me/theorems/429f2a87-deb9-55f7-91ac-c01a07843ef6
-- title:
--   Markov property: $\mathbb E[\xi\,\varphi(X^x_{t+s})]=\mathbb E[\xi\,P_s\varphi(X^x_t)]$ for $\mathcal F_t$-measurable $\xi$
-- statement:
--   Let $X^x_t$ be the solution flow of the limiting diffusion $dX_t=g(X_t)\,dt+\sigma\,dB_t$ (1.1), driven by a standard $d$-dimensional Brownian motion $B$. Write $\mathcal F_t=\sigma(B_r:r\le t)$ for its natural filtration and $P_s\varphi(y)=\mathbb E\,\varphi(X^y_s)$ for the Markov semigroup.
--
--   For every bounded measurable $\varphi:\mathbb R^d\to\mathbb R$, every starting point $x$, all times $t,s\ge0$ and every bounded $\mathcal F_t$-measurable random variable $\xi$:
--
--   1. $y\mapsto P_s\varphi(y)$ is measurable;
--   2. the Markov property holds:
--   $$
--   \mathbb E\big[\xi\,\varphi(X^x_{t+s})\big]=\mathbb E\big[\xi\,(P_s\varphi)(X^x_t)\big],
--   \qquad\text{i.e.}\qquad \mathbb E\big[\varphi(X^x_{t+s})\,\big|\,\mathcal F_t\big]=P_s\varphi(X^x_t).
--   $$
--
--   Taking $\xi\equiv1$ gives the semigroup property $P_{t+s}=P_tP_s$. This property is used throughout Section 3: in the Stein-equation representations of Lemma 3.2 (via Fang et al., Prop. 6.1), and in the proof of Theorem 1.3, where $\mathbb E[|U_j|^2\mid\mathcal F_i]$ is computed by restarting the diffusion at $X^x_i$.
--
--   **Formalization Note** The diffusion is given pathwise (`IsDiffusion`). The filtration is the natural filtration of $B$ written as a supremum of comaps.
-- source:
--   Jin, Pang, Xu, Xu, arXiv:2209.07361v1: Markov semigroup (P_t) of (1.1), p. 4 and Section 3; used in the proof of Lemma 3.2 (Appendix, via Fang-Shao-Xu Prop. 6.1) and in the proof of Theorem 1.3 (p. 17, conditional expectation E[|U_j|^2 | F_i] computed by restarting at X_i^x)

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GPhNGIDiffusion.OccupationCLT

theorem markov_property {d : ℕ} (M : Model d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (φ : E d → ℝ) (hφ : Measurable φ)
    (hb : ∃ K : ℝ, ∀ y, |φ y| ≤ K) (x : E d) (t s : ℝ≥0) (ξ : Ω → ℝ)
    (hξ : Measurable[⨆ r : Set.Iic t, MeasurableSpace.comap (B r.1) inferInstance] ξ)
    (hξb : ∃ K : ℝ, ∀ ω, |ξ ω| ≤ K) :
    Measurable (semigroup P X s φ) ∧
      ∫ ω, ξ ω * φ (X x (t + s) ω) ∂P = ∫ ω, ξ ω * semigroup P X s φ (X x t ω) ∂P := by sorry

end GPhNGIDiffusion.OccupationCLT

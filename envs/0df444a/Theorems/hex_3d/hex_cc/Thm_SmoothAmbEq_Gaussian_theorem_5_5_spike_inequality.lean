-- Prove2me | Theorems.hex_3d.hex_cc.Thm_SmoothAmbEq_Gaussian_theorem_5_5_spike_inequality
-- name    : SmoothAmbEq.Gaussian.theorem_5_5_spike_inequality
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T08:28:17.254908+00:00
-- url     : https://prove2.me/theorems/3dccfb81-b621-5c9e-8b7e-12192e0e9553
-- title:
--   Theorem 5.5 — spike variations of π* do not improve J to first order (Definition 2.1)
-- statement:
--   Consider the Gaussian-prior model of §5 with CARA utility $U(x)=-\frac1ke^{-kx}$ and ambiguity function $\phi(u)=-\frac1\alpha(-u)^\alpha$ ($\alpha\ne0$), $\phi(u)=-\log(-u)$ ($\alpha=0$). Assume $\alpha>\max\{\alpha^*,1-0.5\sigma_0^{-2}\sigma^2T^{-1}\}$, let $(m_1,\dots,m_6)$ solve (5.10) on $[0,T]$, and let $\pi^*$ be the strategy (5.12). For a strategy $\pi$ write
--   $$J(t,x,\beta,\pi)=\mathbb E\big[\phi\big(g^{Z,\pi}(t,x,\beta)\big)\mid\beta_t=\beta\big]=\int\phi\big(g^{z,\pi}(t,x,\beta)\big)\,N(\beta,\zeta(t))(dz),$$
--   where $g^{z,\pi}(t,x,\beta)=\mathbb E[U(X^{z,\pi}_T)\mid X^{z,\pi}_t=x,\beta^z_t=\beta]$, and let $\pi_{t,h}$ be the spike variation equal to $\pi$ on $[t,t+h)$ and to $\pi^*$ elsewhere.
--
--   **Claim.** For every $(t,x,\beta)\in[0,T)\times\mathbb R^2$ and every admissible $\pi\in\Pi$ whose spike variations $\pi_{t,h}$ are admissible for all small $h>0$:
--
--   1. $J(t,x,\beta,\pi_{t,h})$ is finite for all small $h>0$, i.e. $U(X^{z,\pi_{t,h}}_T)$ is integrable for every $z$ and $z\mapsto\phi(g^{z,\pi_{t,h}}(t,x,\beta))$ is integrable under $N(\beta,\zeta(t))$;
--   2. the spike variation does not improve the objective to first order:
--   $$\limsup_{h\to0^+}\frac{J(t,x,\beta,\pi_{t,h})-J(t,x,\beta,\pi^*)}{h}\le0 .$$
--
--   Together with the finiteness of $J(t,x,\beta,\pi^*)$ (a consequence of Theorem 5.5's value identity $g^{z,\pi^*}=g^z$) this is the equilibrium inequality of Definition 2.1, i.e. the first assertion of Theorem 5.5. In the paper it is the conclusion of the verification Theorem 4.5, whose conditions are verified in Steps 1–6 of Appendix G.
--
--   **Formalization Note** The $\limsup$ is written in $\varepsilon$-form and the finiteness of $J$ for the spike variations is stated explicitly, exactly as in the predicate `IsEquilibrium`. The hypotheses are those of Theorem 5.5.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Theorem 5.5, p. 19 (first assertion); Definition 2.1, p. 7; verification Theorem 4.5, p. 13, proved in Appendix F; conditions verified in Appendix G, Steps 1–6, pp. 39–43

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem
import Definitions.hex_60.hex_fe.Def_SmoothAmbEq_Gaussian_Equilibrium
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SmoothAmbEq.Gaussian

/-- Theorem 5.5, p. 19, first assertion, the spike-variation inequality of Definition 2.1
(proved via the verification Theorem 4.5 and Steps 2–6 of Appendix G). Under the hypotheses of
Theorem 5.5, for every `(t, x, β) ∈ [0, T) × ℝ²` and every `π ∈ Π` whose spike variations
`π_{t,h}` are admissible for small `h > 0`, `J(t, x, β, π_{t,h})` is finite for small `h` and
`limsup_{h → 0+} [J(t, x, β, π_{t,h}) - J(t, x, β, π*)] / h ≤ 0` (in `ε`-form). -/
theorem theorem_5_5_spike_inequality (M : Model) (a : ℝ) (ha : IsAlphaStar M a)
    (hα : max a (1 - 1 / 2 * (M.σ ^ 2 / (M.σ₀ ^ 2 * M.T))) < M.α) (c : Coeffs)
    (hc : SolvesODE510 M c) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) :
    ∀ t ∈ Ico 0 M.T, ∀ x β : ℝ, ∀ π : Strategy, Admissible M P W π →
      (∀ᶠ h in 𝓝[>] (0 : ℝ), Admissible M P W (spike π (piStar M c) t h)) →
      (∀ᶠ h in 𝓝[>] (0 : ℝ), HasFiniteJ M P W (spike π (piStar M c) t h) t x β) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
        (J M P W (spike π (piStar M c) t h) t x β - J M P W (piStar M c) t x β) / h ≤ ε := by
  sorry

end SmoothAmbEq.Gaussian

-- Prove2me | Theorems.hex_37.hex_c3.Thm_SmoothAmbEq_Gaussian_value_pi_star
-- name    : SmoothAmbEq.Gaussian.value_pi_star
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:24:49.520997+00:00
-- url     : https://prove2.me/theorems/37c33ca5-0699-5b35-ab8c-c9bd1c21aad4
-- title:
--   Theorem 5.5 (second assertion) — the inside expected utility of π* is g^z of (5.8)–(5.9)
-- statement:
--   Consider the Gaussian-prior model of §5 with CARA utility $U(x)=-\frac1ke^{-kx}$. Let $(m_1,\dots,m_6)$ solve the ODE system (5.10) on $[0,T]$ with $\zeta(t)^{-1}-\alpha m_3(t)>0$, let
--   $$g^z(t,x,\beta)=-\frac1k\exp\Big\{-ke^{r(T-t)}x+f^z(t,\beta)\Big\},\qquad f^z(t,\beta)=\tfrac12m_1(t)\beta^2+m_2(t)\beta z+\tfrac12m_3(t)z^2+m_4(t)\beta+m_5(t)z+m_6(t)$$
--   be the candidate value function (5.8)–(5.9), and let $\pi^*$ be the strategy (5.12).
--
--   **Claim.** For every hypothetical drift $z\in\mathbb R$ and every start $(t,x,\beta)\in[0,T]\times\mathbb R^2$, let $X^{z,\pi^*}$ be the wealth of $\pi^*$ in the inside system started at $X_t=x$, $\beta^z_t=\beta$. Then $U(X^{z,\pi^*}_T)$ is integrable and
--   $$g^{z,\pi^*}(t,x,\beta)=\mathbf E\big[U(X^{z,\pi^*}_T)\,\big|\,X^{z,\pi^*}_t=x,\ \beta^z_t=\beta\big]=g^z(t,x,\beta).$$
--
--   This is the assertion of Theorem 5.5 that the equilibrium value function of the inside expected utility is given by (5.8)–(5.9). It is also the last display of the verification Theorem 4.5. It follows from the martingale property of Step 1 of Appendix G together with the terminal condition (5.15) $g^z(T,x,\beta)=U(x)$.
--
--   **Formalization Note** The inside expected utility is `insideValue`, the expectation of $U$ at the terminal time of the (chosen) strong solution `insideWealth` of the wealth equation (5.2). Only the ODE system (5.10) is assumed. The restriction $\alpha>\max\{\alpha^*,\dots\}$ of Theorem 5.5 is not needed for this identity.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Theorem 5.5, p. 19 ("the equilibrium value function for the inside expected utility is given by (5.8)–(5.9)"); Theorem 4.5, p. 13, last display; proof: Appendix G, Step 1 and Appendix F (proof of Theorem 4.4, first display)

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem
import Definitions.hex_60.hex_fe.Def_SmoothAmbEq_Gaussian_Equilibrium
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SmoothAmbEq.Gaussian

/-- Theorem 5.5, p. 19, second assertion (with Theorem 4.5, p. 13, last display): if `(mᵢ)`
solves (5.10), then for every `z` and every start `(t, x, β) ∈ [0, T] × ℝ²`, the terminal
utility of the wealth of `π*` is integrable and the inside expected utility of `π*` equals the
candidate value function (5.8)–(5.9): `E[U(X^{z,π*}_T) | X_t = x, β^z_t = β] = g^z(t, x, β)`. -/
theorem value_pi_star (M : Model) (c : Coeffs) (hc : SolvesODE510 M c) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ)
    (hW : IsBrownianReal W P) (z t x β : ℝ) (ht : t ∈ Icc 0 M.T) :
    Integrable (fun ω => M.U (insideWealth M P W (piStar M c) z t x β M.T ω)) P ∧
      insideValue M P W (piStar M c) z t x β = gz M c z t x β := by sorry

end SmoothAmbEq.Gaussian

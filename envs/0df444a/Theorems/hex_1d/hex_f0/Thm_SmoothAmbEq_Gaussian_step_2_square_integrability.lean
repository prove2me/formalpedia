-- Prove2me | Theorems.hex_1d.hex_f0.Thm_SmoothAmbEq_Gaussian_step_2_square_integrability
-- name    : SmoothAmbEq.Gaussian.step_2_square_integrability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:53:29.821939+00:00
-- url     : https://prove2.me/theorems/1df0a190-ddba-59b3-b052-79d536fb0c21
-- title:
--   Step 2 of Appendix G: $\mathbf E|g^z_x\pi^z_s|^2,\ \mathbf E|g^z_\beta\zeta(s)|^2\le Ce^{\varepsilon z^2}$
-- statement:
--   Assume the hypotheses of Theorem 5.5: $\alpha>\max\{\alpha^*,1-\frac{\sigma^2}{2\sigma_0^2T}\}$, the coefficients $m_1,\dots,m_6$ solve the ODE system (5.10), and $g^z$ is the candidate function (5.8)–(5.9). Let $\pi$ satisfy condition (ii) of Definition 5.1. Fix $(t,x,\beta)\in[0,T)\times\mathbb R^2$ and $\varepsilon>0$. For a drift $z$, let $X=X^{z,\pi}$ be a solution of the inside wealth equation (5.2) with $X_t=x$, let $\beta^z$ be the posterior mean (C.1) with $\beta^z_t=\beta$, and let $\pi^z_s=\pi(s,X_s,\beta^z_s)$.
--
--   **Claim.** There are $\tilde t\in(t,T)$ and $C>0$ such that for every $z\in\mathbb R$, every such $X$ and every $s\in[t,\tilde t]$,
--   $$\mathbf E\Big[\big|g^z_x(s,X_s,\beta^z_s)\,\pi^z_s\big|^2\Big]\le C e^{\varepsilon z^2},\qquad \mathbf E\Big[\big|g^z_\beta(s,X_s,\beta^z_s)\,\zeta(s)\big|^2\Big]\le C e^{\varepsilon z^2}.$$
--
--   This is the conclusion of Step 2 of Appendix G. It gives the square integrability of the integrands of the two stochastic integrals $\int g^z_x\pi^z\,dW$ and $\int g^z_\beta\zeta\,dW$ in Itô's formula for $g^z(s,X^{z,\pi}_s,\beta^z_s)$, so both are martingales on $[t,\tilde t]$. The constants do not depend on $z$.
--
--   **Formalization Note** Expectations are lower Lebesgue integrals. The partial derivatives are `deriv` of the sections of `gz`. The estimate is pointwise in $s$, so no measurability of $\pi$ in time is needed.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix G (Proof of Theorem 5.5), Step 2, p. 39-40: square integrability of g^z_x(u,X_u,β_u)π_u and g^z_β(u,X_u,β_u)ζ(u), obtained from the growth bounds of g^z and the bound sup_s E[exp(-2b(s)X_s + Cβ_s²)|π_s|^ρ] ≤ C₁e^{εz²}, ρ = 0, 2

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SmoothAmbEq.Gaussian

/-- Appendix G, Step 2 (square integrability, pointwise in time): under the hypotheses of
Theorem 5.5 (with `g^z` the candidate (5.8)–(5.9)), for every `π` satisfying condition (ii) of
Definition 5.1, every `(t, x, β) ∈ [0, T) × ℝ²` and `ε > 0`, there are `t̃ ∈ (t, T)` and `C > 0`
such that for all `z`, every inside wealth `X` started at `(t, x, β)` and `s ∈ [t, t̃]`,
`E|g^z_x(s, X_s, β^z_s) π^z_s|² ≤ C e^{εz²}` and `E|g^z_β(s, X_s, β^z_s) ζ(s)|² ≤ C e^{εz²}`. -/
theorem step_2_square_integrability (M : Model) (a : ℝ) (ha : IsAlphaStar M a)
    (hα : max a (1 - 1 / 2 * (M.σ ^ 2 / (M.σ₀ ^ 2 * M.T))) < M.α) (c : Coeffs)
    (hc : SolvesODE510 M c) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (π : Strategy)
    (hπ : AdmissibleII M P W π) {t : ℝ} (ht : t ∈ Ico 0 M.T) (x β ε : ℝ) (hε : 0 < ε) :
    ∃ tt ∈ Ioo t M.T, ∃ C > (0 : ℝ), ∀ z : ℝ, ∀ X : ℝ → Ω → ℝ,
      IsInsideWealth M P W π z t x β X → ∀ s ∈ Icc t tt,
        (∫⁻ ω, ENNReal.ofReal (|deriv (fun y => gz M c z s y (betaZ M W z t β s ω)) (X s ω)
            * π s (X s ω) (betaZ M W z t β s ω)| ^ 2) ∂P)
          ≤ ENNReal.ofReal (C * Real.exp (ε * z ^ 2)) ∧
        (∫⁻ ω, ENNReal.ofReal (|deriv (fun b => gz M c z s (X s ω) b) (betaZ M W z t β s ω)
            * M.ζ s| ^ 2) ∂P)
          ≤ ENNReal.ofReal (C * Real.exp (ε * z ^ 2)) := by
  sorry

end SmoothAmbEq.Gaussian

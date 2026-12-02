-- Prove2me | Theorems.hex_30.hex_15.Thm_SmoothAmbEq_Gaussian_step_3_moment_bound_measurable
-- name    : SmoothAmbEq.Gaussian.step_3_moment_bound_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:24:16.398215+00:00
-- url     : https://prove2.me/theorems/30156d56-e378-5328-b200-ed58680efc8b
-- title:
--   Second-moment bound $Ce^{\varepsilon z^2}$ for the averaged generator (Appendix G, Step 3)
-- statement:
--   Assume the hypotheses of Theorem 5.5. Let $\pi\in\Pi$ be an admissible feedback strategy which is Borel measurable as a function of $(t,x,\beta)$, and let $(t,x,\beta)\in[0,T)\times\mathbb R^2$. Then for every $\varepsilon>0$ there exist $\tilde t\in(t,T)$ and $C>0$ such that, for all $z\in\mathbb R$ and all $h\in(0,\tilde t-t)$,
--
--   $$\mathbf E\left[\left(\frac1h\int_t^{t+h}\mathcal A^{z,\pi}g^z(u,X^{z,\pi}_u,\beta^z_u)\,du\right)^2\right]\le C\,e^{\varepsilon z^2},$$
--
--   where $X^{z,\pi}$ and $\beta^z$ are the inside wealth and posterior-mean processes started at $X_t=x$, $\beta^z_t=\beta$, $g^z$ is the candidate value function (5.8) and $\mathcal A^{z,\pi}$ is the generator (5.7). In particular $\big(\mathbf E[\frac1h\int_t^{t+h}\mathcal A^{z,\pi}g^z\,du]\big)^2\le Ce^{\varepsilon z^2}$.
--
--   This is the estimate closing Step 3 of the proof of Theorem 5.5 (Appendix G). Its point is the dependence on $z$: only an arbitrarily small Gaussian factor $e^{\varepsilon z^2}$ is lost, which is what Step 4 needs to integrate against the posterior law $N(\beta,\zeta(t))$ of the drift.
--
--   **Formalization Note** The expectation of the square is written as a lower Lebesgue integral of `ENNReal.ofReal` of the square, for every strong solution $X$ of the inside wealth equation. Measurability of $\pi$ is the same added hypothesis as in `step_3_uniform_integrability_measurable`.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, p. 40, Appendix G (proof of Theorem 5.5), end of Step 3 ('Moreover, we have, for all h in (0, t~-t] and z ...')

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SmoothAmbEq.Gaussian

/-- Appendix G, end of Step 3, p. 40 ("Moreover"), for Borel-measurable strategies: for every
`ε > 0` there are `t̃ ∈ (t, T)` and `C > 0` such that for all `z` and `h ∈ (0, t̃ - t)`,
`E[((1/h) ∫_t^{t+h} 𝒜^{z,π} g^z(s, X_s, β^z_s) ds)²] ≤ C e^{εz²}`. -/
theorem step_3_moment_bound_measurable (M : Model) (a : ℝ) (ha : IsAlphaStar M a)
    (hα : max a (1 - 1 / 2 * (M.σ ^ 2 / (M.σ₀ ^ 2 * M.T))) < M.α) (c : Coeffs)
    (hc : SolvesODE510 M c) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P)
    (π : Strategy) (hπm : Measurable (fun q : ℝ × ℝ × ℝ => π q.1 q.2.1 q.2.2))
    (hπ : Admissible M P W π) (t : ℝ) (ht : t ∈ Ico 0 M.T) (x β : ℝ) :
    ∀ ε > (0 : ℝ), ∃ tt ∈ Ioo t M.T, ∃ C > (0 : ℝ), ∀ z : ℝ, ∀ X : ℝ → Ω → ℝ,
      IsInsideWealth M P W π z t x β X → ∀ h : ℝ, 0 < h → h < tt - t →
      ∫⁻ ω, ENNReal.ofReal (((1 / h) *
          ∫ s in t..t + h, gen M z (π s (X s ω) (betaZ M W z t β s ω)) (gz M c z) s (X s ω)
            (betaZ M W z t β s ω)) ^ 2) ∂P ≤ ENNReal.ofReal (C * Real.exp (ε * z ^ 2)) := by sorry

end SmoothAmbEq.Gaussian

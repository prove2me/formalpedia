-- Prove2me | Theorems.hex_14.hex_74.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_laplaceRegularity
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_laplaceRegularity
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-04T07:59:23.082757+00:00
-- url     : https://prove2.me/theorems/1474711e-e36d-551f-bd8c-f878058b572e
-- title:
--   Result 9.10, ladder repair K1 seed REG: regularity of the supremum Laplace transform
-- statement:
--   Seed REG of the attack on node K1 of the ladder repair behind Theorem 9.10 of Kyprianou (2006), Chapter 9: the elementary regularity of the supremum's Laplace transform $\varphi(\theta) = \mathbb{E}[e^{-\theta Y}]$, $Y = \bar X_{e_q}$. First, $\varphi(\theta) \in (0, 1]$ for all $\theta \ge 0$: the integrand lies in $(0, 1]$ a.e. since $Y \ge 0$ a.e., and the integral of a strictly positive integrand over a probability space is strictly positive. Second, $\varphi$ is differentiable at every $\theta > 0$ with $$\varphi'(\theta) = -\,\mathbb{E}\left[Y e^{-\theta Y}\right],$$ by differentiation under the integral sign: on any neighbourhood $t \in (\theta/2, 2\theta)$ the derivative integrand is dominated by the constant $2/\theta$, because $y e^{-t y} \le y e^{-(\theta/2) y} \le 2/\theta$ for $y \ge 0$ (from $e^{a y} \ge a y$). In particular $(1/\varphi)'(\theta) = \mathbb{E}[Y e^{-\theta Y}] / \varphi(\theta)^2 \ge 0$, the order-one case of the Bernstein sign pattern for $1/\varphi$; the higher-order cases are the tilted-moment inequalities that carry the renewal content of K1 and are not asserted here. This node is a proved donor for any analytic attack on K1: it legitimises every manipulation of $\varphi$ and $1/\varphi$ as smooth functions on $(0, \infty)$.
-- source:
--   Kyprianou (2006), Chapter 7 (Laplace transforms of suprema) and Chapter 9, Theorem 9.10 context; seed REG of the K1 attack in the WORMHOLE/MDL v1.1 ladder repair of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-04.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_laplaceRegularity :
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
    (Q : ℕ → Polynomial ℝ)
    (hX : B1.SourceModel P X F)
    (hJump : B1.IsJumpMeasureFor P X jumpMeasure)
    (hn : 1 ≤ n) (hq : 0 < q)
    (hmoment : B1.PositiveJumpMoment jumpMeasure n)
    (hExp : B1.ExponentialHorizon ν q e)
    (hQ : B1.AppellPolynomialFamily (P.prod ν)
      (B1.expMaximum X e) n Q),
    (∀ θ : ℝ, 0 ≤ θ → 0 < (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) ∂(P.prod ν)) ∧
        (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) ∂(P.prod ν)) ≤ 1) ∧
      (∀ θ : ℝ, 0 < θ → HasDerivAt
        (fun t : ℝ => ∫ pair, Real.exp (-t * B1.expMaximum X e pair) ∂(P.prod ν))
        (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) * -(B1.expMaximum X e pair) ∂(P.prod ν))
        θ) := by
  sorry

end Kyprianou.Ch09

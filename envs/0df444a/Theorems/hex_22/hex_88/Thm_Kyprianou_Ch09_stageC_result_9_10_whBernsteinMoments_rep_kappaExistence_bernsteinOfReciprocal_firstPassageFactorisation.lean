-- Prove2me | Theorems.hex_22.hex_88.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_firstPassageFactorisation
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_firstPassageFactorisation
-- status  : Open
-- author  : @pageman
-- created : 2026-12-05T17:21:53.430676+00:00
-- url     : https://prove2.me/theorems/2288aa03-dc6c-5204-af6a-7869658207a7
-- title:
--   Result 9.10, ladder repair K1 chain FP: first-passage factorisation of the supremum Laplace transform at the exponential horizon
-- statement:
--   Node FP of the ladder chain behind node K1 of the ladder repair of Theorem 9.10 of Kyprianou (2006), Chapter 9. In the full model context, write $\varphi(\theta) = \mathbb{E}[e^{-\theta Y}]$ for the Laplace transform of the supremum $Y = \bar X_{e_q}$ at the independent exponential horizon, and let $\tau_a$ be the first weak upcrossing of level $a \ge 0$. Then for every $a \ge 0$ and $\theta \ge 0$, $$\varphi(\theta) = \mathbb{E}\left[e^{-\theta Y} \mathbf{1}_{\{e \le \tau_a\}}\right] + \varphi(\theta)\, \mathbb{E}\left[e^{-\theta X_{\tau_a}} \mathbf{1}_{\{\tau_a < e\}}\right],$$ all expectations over the product space. The identity is the strong Markov property at $\tau_a$ read on the supremum: on $\{\tau_a < e\}$ the running supremum up to $\tau_a$ is $X_{\tau_a}$ itself, and the supremum over the remaining horizon is $X_{\tau_a} + \tilde Y$ with $\tilde Y$ an independent copy of $Y$ (the residual horizon $e - \tau_a$ is again exponential, by memorylessness on the product space), so $\mathbb{E}[e^{-\theta \max(x, x + \tilde Y)}] = e^{-\theta x} \varphi(\theta)$ since $Y \ge 0$. The identity was verified exactly in the Poisson subordinator model at levels $a = 1$ and $a = 2$ (both sides telescope to $q/(q + 1 - e^{-\theta})$) and in the degenerate model $Y = 0$ almost surely before formalisation. In the chain, this node is proved from node BRIDGE, node STOP, and the Chapter 3 strong Markov theorem; node LADDER consumes the identity at all levels simultaneously.
-- source:
--   Kyprianou (2006), Chapters 3, 7 and 9; node FP of the K1 ladder chain in the WORMHOLE/MDL v1.1 ladder repair of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-06.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_firstPassageFactorisation :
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
    (∀ (a θ : ℝ), 0 ≤ a → 0 ≤ θ →
        (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) ∂(P.prod ν)) =
          (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) *
              (if e pair.2 ≤ B1.firstWeakAbove X a pair.1 then 1 else 0) ∂(P.prod ν)) +
            (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) ∂(P.prod ν)) *
              (∫ pair, Real.exp (-θ * (if h : B1.firstWeakAbove X a pair.1 = ⊤ then 0
                    else X (WithTop.untop _ h) pair.1)) *
                (if B1.firstWeakAbove X a pair.1 < e pair.2 then 1 else 0) ∂(P.prod ν))) := by
  sorry

end Kyprianou.Ch09

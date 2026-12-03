-- Prove2me | Theorems.hex_2d.hex_3f.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_laplaceFactorisation
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_laplaceFactorisation
-- status  : Open
-- author  : @pageman
-- created : 2026-12-03T02:09:57.846913+00:00
-- url     : https://prove2.me/theorems/2d3f5bb3-b19f-5578-8d73-e46dfdfe8067
-- title:
--   Result 9.10, Wiener-Hopf build N1: Laplace factorisation at the exponential horizon
-- statement:
--   Node N1 of the Wiener–Hopf build behind Theorem 9.10 of Kyprianou (2006), Chapter 9: the factorisation itself. In the full model context there is a Lévy–Khintchine pair $(b, \sigma^2)$ for the given jump measure (restated verbatim from `IsJumpMeasureFor`) and there are Laplace factors $\varphi^+$, $\varphi^-$ such that for every $\theta \ge 0$: $\varphi^+(\theta)$ is the Laplace transform of the supremum $Y = \bar X_{e_q}$, $\varphi^-(\theta)$ is the Laplace transform of the residual $X_{e_q} - Y$, and $$\varphi^+(\theta)\,\varphi^-(\theta) = \frac{q}{q - \psi_L(\theta)},$$ where $\psi_L$ is the Laplace exponent built from the same triplet. This is the Baxter–Donsker / Wiener–Hopf identity (Kyprianou, Theorems 6.5–6.6) in the Laplace domain at the independent exponential horizon; the mechanism is the memorylessness of the clock together with stationary independent increments. It is the hardest node of the build: no platform definition currently relates the law of the pathwise supremum to the triplet.
-- source:
--   Kyprianou (2006), Theorems 6.5-6.6 and Chapter 9, Theorem 9.10 context; node N1 of the WORMHOLE/MDL v1.1 decomposition of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-03.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_laplaceFactorisation :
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
    ∃ b variance : ℝ, (0 ≤ variance ∧
      ∀ θ : ℝ,
        Integrable (fun y : ℝ => Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1 - Complex.I * (θ : ℂ) * (y : ℂ) * (if |y| < 1 then (1 : ℂ) else 0)) jumpMeasure ∧
        ∀ t : ℝ≥0,
          (∫ ω, Complex.exp (Complex.I * (θ : ℂ) * (X t ω : ℂ)) ∂P) =
          Complex.exp ((t : ℝ) * (Complex.I * (b : ℂ) * (θ : ℂ) -
            (variance : ℂ) * (θ : ℂ) ^ 2 / 2 +
            ∫ y, (fun y : ℝ => Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1 - Complex.I * (θ : ℂ) * (y : ℂ) * (if |y| < 1 then (1 : ℂ) else 0)) y ∂jumpMeasure))) ∧
      ∃ φp φm : ℝ → ℂ, (∀ θ : ℝ, 0 ≤ θ →
        (∫ pair, Complex.exp (-(θ : ℂ) * (B1.expMaximum X e pair : ℂ)) ∂(P.prod ν)) = φp θ ∧
        (∫ pair, Complex.exp (-(θ : ℂ) * ((X (WithTop.untopD 0 (e pair.2)) pair.1 - B1.expMaximum X e pair : ℝ) : ℂ)) ∂(P.prod ν)) = φm θ ∧
        φp θ * φm θ = (q : ℂ) / ((q : ℂ) - (-(b : ℂ) * (θ : ℂ) + (variance : ℂ) * (θ : ℂ) ^ 2 / 2 +
          ∫ y, (Complex.exp (-(θ : ℂ) * (y : ℂ)) - 1 + (θ : ℂ) * (y : ℂ) * (if |y| < 1 then (1 : ℂ) else 0)) ∂jumpMeasure))) := by
  sorry

end Kyprianou.Ch09

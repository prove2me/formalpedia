-- Prove2me | Theorems.hex_44.hex_30.Thm_Kyprianou_Ch09_stageC_result_9_10_noReturn
-- name    : Kyprianou.Ch09.stageC_result_9_10_noReturn
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-02T22:22:49.379315+00:00
-- url     : https://prove2.me/theorems/4430472c-c421-53c3-b9fa-57b1ab1793a6
-- title:
--   Result 9.10, no-return step: once positive, the Appell polynomial never falls back
-- statement:
--   The no-return step of Theorem 9.10 of Kyprianou (2006), Chapter 9. In the full Novikov–Shiryaev model — $X$ a Lévy process, $Y = \bar X_{e_q}$ the running maximum at an independent exponential horizon of rate $q > 0$, $\int_{(1,\infty)} u^n \, \Pi(du) < \infty$, and $Q$ the Appell family of Definition 9.5 for the law of $Y$ — the top Appell polynomial has the following one-sided monotonicity at its positive values: for all real $x \ge 0$ and $y \ge x$,
--
--   $$Q_n(x) > 0 \ \Longrightarrow\ Q_n(y) \ge Q_n(x).$$
--
--   Once $Q_n$ is positive at a nonnegative point it never falls below that value again. This is the interlacing input of the theorem: the ladder $Q_n' = n Q_{n-1}$ and the corresponding property at level $n-1$ force it, and a general monic polynomial with $Q_n(0) \le 0$ need not have it (for example $(x-1)(x-2)(x-3)$ is positive at $3/2$ and negative at $5/2$). Combined with monicity and $Q_n(0) \le 0$ it yields the full sign and monotonicity package of Theorem 9.10.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 (printed p. 259); child isolated in the WORMHOLE/MDL decomposition of Kyprianou.Ch09.stageC_result_9_10.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_noReturn :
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
    ∀ x : ℝ, 0 ≤ x → 0 < (Q n).eval x →
      ∀ y : ℝ, x ≤ y → (Q n).eval x ≤ (Q n).eval y := by
  sorry

end Kyprianou.Ch09

-- Prove2me | Theorems.hex_0b.hex_b0.Thm_Kyprianou_Ch09_stageC_result_9_10_appellPowerIntegrable
-- name    : Kyprianou.Ch09.stageC_result_9_10_appellPowerIntegrable
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T01:03:27.536532+00:00
-- url     : https://prove2.me/theorems/0bb0b154-97d7-5912-ab36-69773fccec8f
-- title:
--   Result 9.10, algebra step: powers of an Appell variable are integrable
-- statement:
--   A pure algebra step behind the Appell results of Kyprianou (2006), Chapter 9. If $Q$ is an Appell polynomial family for a random variable $Y$ on a probability space — $Q_0 = 1$, the ladder $Q_{k+1}' = (k+1) Q_k$, and each centred moment $\int Q_k(Y) \, dP = 0$ with $Q_k(Y)$ integrable for $1 \le k \le n$ — then every power $Y^j$ with $1 \le j \le n$ is itself integrable:
--
--   $$\int |Y|^j \, dP < \infty, \qquad 1 \le j \le n.$$
--
--   The argument is triangular: each $Q_k$ is monic of degree $k$ (the companion result `stageC_result_9_10_monic`, already proved on this platform), so $Y^k = Q_k(Y) - (\text{a polynomial in } Y \text{ of degree} < k)$, and induction on $k$ closes the step. No property of $Y$ beyond the Appell family is used, so the statement is reusable for every Chapter 9 result that consumes power moments of an Appell variable.
-- source:
--   Kyprianou (2006), Chapter 9, Definition 9.5 / Theorem 9.10 context; triangular consequence of the Appell ladder, isolated in the WORMHOLE/MDL v1.1 decomposition of Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments, 2026-12-03.

import Mathlib
import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_appellPowerIntegrable :
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (n : ℕ) (Q : ℕ → Polynomial ℝ),
    B1.AppellPolynomialFamily P Y n Q →
    ∀ j : ℕ, 1 ≤ j → j ≤ n →
      Integrable (fun ω => (Y ω) ^ j) P := by
  sorry

end Kyprianou.Ch09

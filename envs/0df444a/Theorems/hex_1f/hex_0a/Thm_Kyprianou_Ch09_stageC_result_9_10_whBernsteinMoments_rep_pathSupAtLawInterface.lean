-- Prove2me | Theorems.hex_1f.hex_0a.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_pathSupAtLawInterface
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_pathSupAtLawInterface
-- status  : Disproved
-- author  : @pageman
-- created : 2026-12-03T02:09:56.922846+00:00
-- url     : https://prove2.me/theorems/1f0aa06d-e6ab-56da-9cd2-2079c5f7ba20
-- title:
--   Result 9.10, Wiener-Hopf build N0: the exponential-horizon maximum has a law
-- statement:
--   Node N0 of the Wiener–Hopf build behind Theorem 9.10 of Kyprianou (2006), Chapter 9: the law interface for the exponential-horizon maximum. The Chapter 9 definitions introduce $Y = \bar X_{e_q}$ purely pathwise, as a supremum of real numbers, and no platform statement licenses even forming its law. This node supplies exactly that interface, from the source model alone (a Lévy process, hence a.e. càdlàg paths): $Y$ is a.e. measurable on the product space, a.e. nonnegative (the time set always contains $0$ and $X_0 = 0$), and its pushforward law is a probability measure supported on $[0, \infty)$. The proof is path regularity only: on càdlàg paths the supremum over $[0, T]$ equals a supremum over a countable dense set of times, joined with the endpoint value. No factorisation, no moments, no Appell structure is used.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; node N0 of the WORMHOLE/MDL v1.1 decomposition of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-03.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_pathSupAtLawInterface :
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (hX : B1.SourceModel P X F),
    AEMeasurable (B1.expMaximum X e) (P.prod ν) ∧
    (∀ᵐ pair ∂(P.prod ν), 0 ≤ B1.expMaximum X e pair) ∧
    IsProbabilityMeasure ((P.prod ν).map (B1.expMaximum X e)) ∧
    (P.prod ν).map (B1.expMaximum X e) (Set.Iio 0) = 0 := by
  sorry

end Kyprianou.Ch09

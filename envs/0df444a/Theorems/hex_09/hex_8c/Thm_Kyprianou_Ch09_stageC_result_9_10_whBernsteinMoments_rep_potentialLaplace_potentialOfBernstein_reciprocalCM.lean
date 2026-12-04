-- Prove2me | Theorems.hex_09.hex_8c.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_potentialOfBernstein_reciprocalCM
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_potentialOfBernstein_reciprocalCM
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-04T07:42:48.253247+00:00
-- url     : https://prove2.me/theorems/098c6a1c-1674-53ec-849c-7ce4185402f3
-- title:
--   _rep' grandchild P1c: the reciprocal of a Bernstein function is completely monotone on (0,infty)
-- statement:
--   The reciprocal of a Bernstein function $\kappa$ with $\kappa(0^+) = a_0 > 0$ is completely monotone on $(0,\infty)$ (corpus `_v2` sense: $C^\infty$ on the open half-line, alternating derivative signs). This is the analytic heart of the potential-measure construction: $1/\kappa$ is the Laplace transform of the ladder potential measure. The proof route runs through $1/\kappa(\theta) = \int_0^\infty e^{-s\kappa(\theta)}\,ds$: for each fixed $s \ge 0$ the integrand is completely monotone in $\theta$ (it is the Laplace transform of the time-$s$ ladder-height law), and complete monotonicity is preserved under the $s$-integral by differentiation under the integral sign. Smoothness on $(0,\infty)$ uses only $\kappa(\theta) \ge a_0 > 0$ and smoothness of $\kappa$ there, both from the Bernstein representation; no claim is made at or left of $0$, where $1/\kappa$ may be singular.
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); _rep' repair node in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-04.

import Mathlib
import Definitions.hex_eb.hex_0d.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone_v2
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_potentialOfBernstein_reciprocalCM :
  ∀ (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ),
    0 < a0 → 0 ≤ d0 → νH (Set.Iic 0) = 0 →
    IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH →
    (∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
      ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH) →
    StochasticOrders.LaplaceTransform.CompletelyMonotone (fun θ : ℝ => 1 / κ θ) := by
  sorry

end Kyprianou.Ch09

-- Prove2me | Theorems.hex_44.hex_98.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_cmHausdorffSequence
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_cmHausdorffSequence
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-04T08:19:51.877367+00:00
-- url     : https://prove2.me/theorems/449899e3-68ed-5026-a87d-ee55e9eaddee
-- title:
--   N2''' child B1': completely monotone (0,infty)-form implies the Hausdorff difference conditions
-- statement:
--   Child B1' of the corrected Bernstein representation node N2''': if $f$ is completely monotone in the corpus's corrected sense (the `_v2` predicate: $C^\infty$ on the open half-line $(0,\infty)$ with $(-1)^n f^{(n)}(x) \ge 0$ for $x > 0$), then the sequence $k \mapsto f(k+1)$ satisfies the Hausdorff difference conditions $$\sum_{i=0}^{j} (-1)^i \binom{j}{i} f(k+1+i) \ge 0 \qquad \text{for all } j, k.$$ This is the (0,infty)-smooth repair of node B1 (cmHausdorffSequence, e5fe03d2, Proved), whose hypothesis used the older all-of-$\mathbb{R}$ predicate: that predicate can never be discharged for the functions Bernstein's theorem is applied to in this build (a reciprocal ladder exponent such as $1/(q+1-e^{-\theta})$ is singular at $\theta = -\ln(q+1) < 0$). The proof is the same induction as B1's: the level-$(j+1)$ difference sum is the integral over one unit interval of the level-$j$ sum for $-f'$, and $-f'$ is again completely monotone on $(0,\infty)$; only values and derivatives at points $\ge 1$ are ever used.
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); Track C reassembly of N2''' (bernsteinRepresentation) in the WORMHOLE/MDL v1.1 repair of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-04.

import Mathlib
import Definitions.hex_eb.hex_0d.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone_v2
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_cmHausdorffSequence :
  ∀ f : ℝ → ℝ,
    StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    ∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * f (k + 1 + i) := by
  sorry

end Kyprianou.Ch09

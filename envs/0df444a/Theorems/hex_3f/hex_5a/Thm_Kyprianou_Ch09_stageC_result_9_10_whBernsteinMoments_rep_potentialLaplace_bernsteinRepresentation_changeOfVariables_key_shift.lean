-- Prove2me | Theorems.hex_3f.hex_5a.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_shift
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_shift
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T17:47:48.678333+00:00
-- url     : https://prove2.me/theorems/3f5a0a1a-e4d1-5b3f-a58f-b84bf76eac59
-- title:
--   KEY chain leaf KEY-SHIFT: step-h difference positivity of a completely monotone function
-- statement:
--   First leaf of the KEY (Post-Widder) chain inside B3' (changeOfVariables): if $f$ is completely monotone in the corpus's corrected sense (the `_v2` predicate: $C^\infty$ on $(0,\infty)$ with $(-1)^n f^{(n)}(x) \ge 0$ for $x > 0$), then for every step $h > 0$ and all $j, k$, $$\sum_{i=0}^{j} (-1)^i \binom{j}{i} f(1 + (k+i)h) \ge 0.$$ This is B1' (cmHausdorffSequence, Proved) with the step and base point freed: at $h = 1$ and base point $k+1$ it recovers B1''s conclusion. The proof is B1''s own argument transported to general $h$: the level-$(j+1)$ difference sum is the integral over one step interval $[x, x+h]$ of the level-$j$ sum for $-f'$, and $-f'$ is again completely monotone on $(0,\infty)$; only values and derivatives at points $> 0$ are used. These positivities are exactly B2's Hausdorff hypothesis for the step-$h$ weights of the Post-Widder approximants in KEY-PW.
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); Track A Bernstein extension build (B2 + B3') for N2''' (bernsteinRepresentation), KEY/Post-Widder chain leaf KEY-SHIFT, 2026-12-06.

import Mathlib
import Definitions.hex_eb.hex_0d.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone_v2
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_shift :
  ∀ (f : ℝ → ℝ), StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    ∀ (h : ℝ), 0 < h → ∀ j k : ℕ,
      0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * f (1 + (k + i) * h) := by
  sorry

end Kyprianou.Ch09

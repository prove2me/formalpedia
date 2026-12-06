-- Prove2me | Theorems.hex_46.hex_f5.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_weights
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_weights
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T17:50:23.75621+00:00
-- url     : https://prove2.me/theorems/46f5b8cd-1f85-5ab3-8da1-536a94ba2cef
-- title:
--   Result 9.10, Bernstein build B2-W1: Hausdorff weights — positivity and mass identity
-- statement:
--   Leaf B2-W1 of the Hausdorff route to Bernstein's representation theorem (node B2, the Hausdorff moment problem on $[0,1]$). For a real sequence $a$ satisfying the Hausdorff difference-positivity hypothesis $\sum_{i=0}^{j} (-1)^i \binom{j}{i} a_{k+i} \ge 0$ for all $j, k$, the Bernstein/Hausdorff weights $w_{n,k} = \binom{n}{k} \sum_{i=0}^{n-k} (-1)^i \binom{n-k}{i} a_{k+i}$ are nonnegative for $k \le n$, and they have total mass $\sum_{k=0}^{n} w_{n,k} = a_0$ (binomial inversion: $\sum_k \binom{n}{k} ((-\Delta)^{n-k} a)(k) = a_0$). Pure finite combinatorics — the difference-operator algebra; these weights are the masses of the approximating measures in the Hausdorff existence proof.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; Track A Bernstein extension build, leaf B2-W1 of the Hausdorff moment problem B2 (45d63946) per leaves/DECOMPOSITION.md, WORMHOLE/MDL v1.1, 2026-12-06.

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_weights :
  ∀ a : ℕ → ℝ,
    (∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * a (k + i)) →
    ∀ n : ℕ, (∀ k : ℕ, k ≤ n →
        0 ≤ (n.choose k : ℝ) * ∑ i ∈ Finset.range (n - k + 1), (-1 : ℝ) ^ i * ((n - k).choose i : ℝ) * a (k + i)) ∧
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
        (∑ i ∈ Finset.range (n - k + 1), (-1 : ℝ) ^ i * ((n - k).choose i : ℝ) * a (k + i)) = a 0 := by
  sorry

end Kyprianou.Ch09

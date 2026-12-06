-- Prove2me | Theorems.hex_45.hex_d6.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T12:43:52.194836+00:00
-- url     : https://prove2.me/theorems/45d63946-a0dc-531c-98a3-ecab18a37acf
-- title:
--   Result 9.10, Bernstein build B2: the Hausdorff moment problem on [0,1]
-- statement:
--   Node B2 of the Hausdorff route to Bernstein's representation theorem (repaired node N2'): Hausdorff's moment theorem. A real sequence $(a_k)$ that is completely monotone in the difference sense, $$\sum_{i=0}^{j} (-1)^i \binom{j}{i} a_{k+i} \ge 0 \qquad \forall j, k \ge 0,$$ is the moment sequence of a positive measure $\gamma$ on $[0,1]$: $a_k = \int_0^1 u^k \, \gamma(du)$ for all $k$. This is the crux of the B-chain: Mathlib (rev 0df444a) has Bernstein polynomials and the Weierstrass theorem, and a Stieltjes-function measure construction, but no Helly selection theorem; the classical proof builds approximating measures from Bernstein polynomials and extracts a limit measure, which here must be built by hand. Pure real analysis; no probability.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; WORMHOLE/MDL v1.1 R3/N3 decomposition of stageC_result_9_10_whBernsteinMoments_rep_cmDensity and of the repaired Bernstein node N2', 2026-12-03.

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem :
  ∀ a : ℕ → ℝ,
    (∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * a (k + i)) →
    ∃ γ : Measure ℝ, γ (Set.Icc 0 1)ᶜ = 0 ∧
      ∀ k : ℕ, a k = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ := by
  sorry

end Kyprianou.Ch09

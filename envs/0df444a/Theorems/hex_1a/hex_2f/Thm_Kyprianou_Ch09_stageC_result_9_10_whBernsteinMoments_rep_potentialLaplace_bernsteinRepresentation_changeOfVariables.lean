-- Prove2me | Theorems.hex_1a.hex_2f.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-04T08:19:52.697486+00:00
-- url     : https://prove2.me/theorems/1a2fc50a-0c27-51a4-a3f3-dd7a18cd23f9
-- title:
--   N2''' child B3': Hausdorff moments on [0,1] plus complete monotonicity give the Laplace representation (atom at 0 allowed)
-- statement:
--   Child B3' of the corrected Bernstein representation node N2''': if $f$ is completely monotone on $(0,\infty)$ (the `_v2` predicate) and its integer values $f(k+1)$ are the moments of a measure $\gamma$ on $[0,1]$, then $f$ has a Laplace representation $$f(x) = \int_{[0,\infty)} e^{-xt}\,\sigma(dt), \qquad x > 0,$$ with $\sigma((-\infty, 0)) = 0$ — the atom at $0$ is ALLOWED ($\sigma(\{0\}) = \lim_{x\to\infty} f(x) \ge 0$). This repairs node B3 (changeOfVariables, 92c4b611), which is false in substance for two reasons: its hypothesis used the all-of-$\mathbb{R}$ completely monotone predicate, and its conclusion demanded $\sigma((-\infty, 0]) = 0$, excluding the atom at $0$ — for $f \equiv 1$ and $\gamma = \delta_1$ all of B3's hypotheses hold, but Laplace uniqueness forces $\sigma = \delta_0$, so no witness exists. The proof of B3' is the classical change of variables $u = e^{-t}$ pushing $\gamma$ forward to $[0,\infty)$, giving the representation at integer points $x = k+1$, extended to all $x > 0$ by complete monotonicity and Laplace uniqueness.
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); Track C reassembly of N2''' (bernsteinRepresentation) in the WORMHOLE/MDL v1.1 repair of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-04.

import Mathlib
import Definitions.hex_eb.hex_0d.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone_v2
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables :
  ∀ f : ℝ → ℝ, ∀ γ : Measure ℝ,
    StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    γ (Set.Icc 0 1)ᶜ = 0 →
    (∀ k : ℕ, f (k + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ) →
    ∃ σ : Measure ℝ, σ (Set.Iio 0) = 0 ∧
      ∀ x : ℝ, 0 < x → f x = ∫ t in Set.Ici (0 : ℝ), Real.exp (-x * t) ∂σ := by
  sorry

end Kyprianou.Ch09

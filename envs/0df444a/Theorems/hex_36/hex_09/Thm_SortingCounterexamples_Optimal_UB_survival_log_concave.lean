-- Prove2me | Theorems.hex_36.hex_09.Thm_SortingCounterexamples_Optimal_UB_survival_log_concave
-- name    : SortingCounterexamples.Optimal.UB.survival_log_concave
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:44:10.957164+00:00
-- url     : https://prove2.me/theorems/36092cd5-b1cc-4a3d-b6f8-9a286c8ac954
-- title:
--   Halfspace masses of a log-concave density are log-concave in the offset
-- statement:
--   Let $p:\mathbb R^n\to[0,\infty)$ be measurable, integrable and log-concave, and let $a\in\mathbb R^n$. Then the function
--   $$t\ \longmapsto\ \int_{\{x\,:\,t\le \langle a,x\rangle\}} p(x)\,dx$$
--   is log-concave on $\mathbb R$.
--
--   Indeed $(t,x)\mapsto p(x)\,\mathbf 1[t\le\langle a,x\rangle]$ is log-concave on $\mathbb R\times\mathbb R^n$ and the claim is its marginal in $t$ (Prékopa's theorem). This is the step that reduces Grünbaum's inequality for log-concave densities (Theorem 4.1 of the source) to dimension one.
--
--   **Formalization Note** This is an auxiliary lemma of the mission's decomposition, stated in the mission's own definitions (`Def_SortingCounterexamples_Optimal_Protocol`, `Def_SortingCounterexamples_Optimal_WeightedUpdate`).
-- source:
--   N. Alon, S. Moran, S. Moran, Sorting from Counterexamples, STOC 2027 submission #549, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/549.pdf, proof of Theorem 4.1 (via Prékopa–Leindler; Lovász–Vempala 2007, Lemma 5.12)

import Mathlib
import Definitions.hex_56.hex_18.Def_LogConcaveOn

open MeasureTheory

namespace SortingCounterexamples.Optimal

/-- For a measurable integrable log-concave `p` on `ℝⁿ` and a direction `a`, the halfspace mass
`t ↦ ∫_{t ≤ ⟨a, x⟩} p` is log-concave on `ℝ`. -/
theorem UB.survival_log_concave {n : ℕ} (p : (Fin n → ℝ) → ℝ) (hmeas : Measurable p)
    (hlc : ConvexOptimization.LogConcaveOn Set.univ p) (hint : Integrable p)
    (a : Fin n → ℝ) :
    ConvexOptimization.LogConcaveOn Set.univ
      (fun t : ℝ => ∫ x in {x : Fin n → ℝ | t ≤ ∑ i, a i * x i}, p x) := by sorry

end SortingCounterexamples.Optimal

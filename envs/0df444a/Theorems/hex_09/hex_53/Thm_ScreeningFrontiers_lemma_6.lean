-- Prove2me | Theorems.hex_09.hex_53.Thm_ScreeningFrontiers_lemma_6
-- name    : ScreeningFrontiers.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:47.443582+00:00
-- url     : https://prove2.me/theorems/09537d61-1c56-542c-9ef6-22d7c8760c7d
-- title:
--   Lemma 6 (Finite Approximation) — V(X(n)) → V(X) for finite X(n)
-- statement:
--   In the main model, for every admissible type distribution and redistributive welfare weight, there are finite sets $X(n)\subseteq X$ with $V(X(n))\to V(X)$, where $V(Y)$ is the supremum of the objective over IC and IR mechanisms with range in $Y$.
--
--   Differences from the source:
--   - encoding: X a compact metric space → a compact metrizable topological space with its Borel σ-algebra; reason: no statement depends on the choice of metric
--   - encoding: mechanisms are measurable maps → measurable maps whose value and payment are integrable under the type distribution; reason: automatic for IC/IR mechanisms: the indirect utility is monotone and bounded, so payments are bounded
--   - encoding: F continuously differentiable with a positive density f on [t̲,t̄] → a density f continuous and positive on [t̲,t̄] with ∫ f = 1, t̲ < t̄; reason: same distributions
--   - encoding: V(Y) := sup over IC, IR mechanisms with range in Y, a real number → the supremum in EReal and convergence in EReal; reason: V is finite here (p. 56), so convergence agrees
--   - reading: "for any compact metric X" → for every X, value v, type distribution and weight satisfying the main model's standing assumptions; reason: Lemma 6 is stated and used within the main model (p. 56)
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Lemma 6, p. 56

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms

open MeasureTheory Set Filter Topology

namespace ScreeningFrontiers

/-- **Lemma 6 (Finite Approximation)** (arXiv:2602.20087v2, Lemma 6, p. 56). For any compact
metric `X`, there exists a sequence `X(n) ⊆ X` where each `X(n)` is finite such that
`lim_{n→∞} V(X(n)) = V(X)`, where `V(Y)` is the supremum of the objective over IC and IR
mechanisms with range in `Y` (p. 56).

Stated in the main model, for every admissible type distribution and redistributive welfare
weight. -/
theorem lemma_6 {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt)
    (f : ℝ → ℝ) (hf : IsAdmissibleDensity tl th f)
    (lam : ℝ → ℝ) (hlam : IsRedistributive (Icc tl th) (densityMeasure tl th f) lam) :
    ∃ Xn : ℕ → Set X, (∀ n, (Xn n).Finite) ∧
      Tendsto (fun n => menuValue v (Icc tl th) (densityMeasure tl th f) lam (Xn n)) atTop
        (𝓝 (menuValue v (Icc tl th) (densityMeasure tl th f) lam univ)) := by sorry

end ScreeningFrontiers

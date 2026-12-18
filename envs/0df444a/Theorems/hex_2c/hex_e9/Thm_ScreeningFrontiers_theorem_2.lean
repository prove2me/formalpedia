-- Prove2me | Theorems.hex_2c.hex_e9.Thm_ScreeningFrontiers_theorem_2
-- name    : ScreeningFrontiers.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:56.332977+00:00
-- url     : https://prove2.me/theorems/2ce9c229-8902-56bf-97d5-63cd8a9db4a9
-- title:
--   Theorem 2 — any strong frontier is optimal among stochastic mechanisms
-- statement:
--   In the main model, let $X^\star$ be a strong frontier. For every admissible type distribution and every redistributive welfare weight, some deterministic IC and IR mechanism with allocations in $X^\star\cup\{\emptyset\}$ is at least as good as every IC and IR stochastic mechanism $T\to\Delta(X)\times\mathbb R$.
--
--   Differences from the source:
--   - encoding: allocation space X augmented with the outside option ∅ (p. 10, footnote 11) → a compact metrizable space X with an isolated point o, v(o,·) = 0; the menu is stated as Xs ∪ {o}; reason: same objects: every menu contains ∅
--   - encoding: X a compact metric space → a compact metrizable topological space with its Borel σ-algebra; reason: no statement depends on the choice of metric
--   - encoding: surplus and elasticity orders defined on demand curves P(x,q) = v(x,F⁻¹(1−q)), strict for q ∈ (0,1) → type-space forms (1), (2) of p. 12 on [t̲,t̄], strict on (t̲,t̄), with d/dt log v = v_t / v; reason: equivalent because F is a strictly increasing bijection [t̲,t̄] → [0,1] (p. 12, footnote 13)
--   - encoding: ordered incremental elasticity property η(x_{s₂},q|x_{s₁}) > η(x_{s₃},q|x_{s₂}) for q ∈ (0,1), incremental demand curves downward sloping → footnote 17's type-space form on interior types, increments nondecreasing in t; reason: equivalent (p. 16, footnote 17)
--   - encoding: mechanisms are measurable maps → measurable maps whose value and payment are integrable under the type distribution; reason: automatic for IC/IR mechanisms: the indirect utility is monotone and bounded, so payments are bounded
--   - encoding: F continuously differentiable with a positive density f on [t̲,t̄] → a density f continuous and positive on [t̲,t̄] with ∫ f = 1, t̲ < t̄; reason: same distributions
--   - reading: a strong frontier is a surplus-elasticity frontier with the ordered incremental elasticity property → the property is required of the menu X⋆ ∪ {∅}, so ∅ is the base of the increments; reason: menus contain ∅ (footnote 11); Appendix A.5, (A.4), p. 68 takes y₀ = ∅
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Theorem 2, p. 16

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Theorem 2** (arXiv:2602.20087v2, Theorem 2, p. 16). Any strong frontier is optimal among
stochastic mechanisms.

In the main model, let `Xs` be a strong frontier (a surplus-elasticity frontier whose menu
`Xs ∪ {o}` has the ordered incremental elasticity property). Then for every admissible type
distribution and every redistributive welfare weight, some deterministic IC and IR mechanism with
allocations in `Xs ∪ {o}` is optimal among all IC and IR stochastic mechanisms `T → ∆(X) × ℝ`. -/
theorem theorem_2 {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt)
    (Xs : Set X) (hXs : IsStrongFrontier v vt o tl th Xs)
    (f : ℝ → ℝ) (hf : IsAdmissibleDensity tl th f)
    (lam : ℝ → ℝ) (hlam : IsRedistributive (Icc tl th) (densityMeasure tl th f) lam) :
    OptimalAmongStochastic v (Icc tl th) univ (densityMeasure tl th f) lam (insert o Xs) := by sorry

end ScreeningFrontiers

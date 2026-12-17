-- Prove2me | Theorems.hex_26.hex_06.Thm_WaterFillingMinimax_corollary_4
-- name    : WaterFillingMinimax.corollary_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:38:00.36299+00:00
-- url     : https://prove2.me/theorems/2606814c-1925-59cf-b3d8-bb4d1be67701
-- title:
--   Corollary 4 — against adaptive adversaries water-filling minimizes $\alpha$-regret among all randomized policies
-- statement:
--   Fix $n,m$, $q>0$, $\alpha>0$ and a (possibly randomized) allocation policy $\mathcal A$. The $\alpha$-regrets against an adaptive adversary satisfy:
--   1. for every Schur-concave $f:\mathbb R^n_{\ge0}\to\mathbb R_{\ge0}$ that is Borel measurable or for which every adaptive sequence in $\mathcal E_{n,m,q}$ gives $\mathcal A$ an integrable cost, $\mathrm{Reg}^{\max}_{(n,m,q),\alpha,f}(\mathrm{WF})\le\mathrm{Reg}^{\max}_{(n,m,q),\alpha,f}(\mathcal A)$;
--   2. for every Schur-convex $g:\mathbb R^n_{\ge0}\to\mathbb R_{\ge0}$ that is Borel measurable or for which every adaptive sequence in $\mathcal E_{n,m,q}$ gives $\mathcal A$ an integrable cost, $\mathrm{Reg}^{\min}_{(n,m,q),\alpha,g}(\mathrm{WF})\le\mathrm{Reg}^{\min}_{(n,m,q),\alpha,g}(\mathcal A)$.
--
--   Differences from the source:
--   - reading: E[α f(OPT(A, E)) − f(A(E))] for a Schur-concave (Schur-convex) objective → Measurable f, or A's adaptive cost integrand is integrable against every adaptive sequence in InAdaptClass m q (same for g); reason: the paper's expectation presupposes that the cost is integrable; Schur-monotone functions need not be measurable (any function of the total is Schur-concave); every deterministic A and every measurable objective are covered; excluded: a non-measurable objective with a randomized A for which some adaptive sequence has no expected cost, where the paper's regret of A is undefined
--   - reading: sup over adaptive E ∈ E_{n,m,q} → sup over adaptive sequences in InAdaptClass whose cost integrand is integrable; reason: the expectation must exist; bounded measurable costs are integrable
--   - encoding: the two claims joined by 'or' (Schur-concave f maximized, or Schur-convex g minimized) → the conjunction of the two claims; reason: the paper states both claims
--   - encoding: max_{ℓ∈Δ(E)} f(ℓ), min_{ℓ∈Δ(E)} g(ℓ), sup over E of the costs → ⨆ / ⨅ in EReal (optMax, optMin, regMax, regMin); reason: the maximum is attained at OPT(E) for Schur-monotone objectives (Fact 2); EReal avoids junk values of real sSup
--   - encoding: Reg of a deterministic policy (WF) → detRegMax/detRegMin: the randomized regret on the one-point space Unit with the Dirac measure; reason: a deterministic policy is the randomized policy with a trivial seed space
--   - encoding: objective f : ℝⁿ_{≥0} → ℝ_{≥0} → f : (Fin n → ℝ) → ℝ with NonnegObjective f and Schur/symmetry/concavity conditions on the orthant only; reason: values off the orthant are never used; same objectives
--   - encoding: (possibly randomized) allocation policy A, E[·] over its randomness → probability space (Ω, μ) with a deterministic non-anticipating policy A ω for each ω and ω ↦ A_ω(E) measurable for every E (IsRandPolicy); E[·] is the Bochner integral; reason: a mixed policy; behavioural randomization is equivalent; measurability makes E[A(E)] defined
--   - encoding: a policy maps the current node and the history of arrivals and decisions to a feasible allocation → PolicyFn n = History n → Request n → ℝⁿ with IsPolicy: the allocation is in Δ(N, q) for every playable request after every history; reason: non-anticipating by construction; requiring feasibility also after unreachable histories loses no policy (extend it arbitrarily feasibly)
--   - encoding: offline nodes [n], online nodes t ∈ [m] (1-based) → Fin n, Fin m (0-based); reason: Lean indexing convention; same instances
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Corollary 4, p. 24

import Mathlib
import Definitions.hex_13.hex_2a.Def_WaterFillingMinimax_Adaptive

open Finset MeasureTheory RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Corollary 4** (Adaptive Minimax Optimality; Banerjee, Deo-Campo Vuong and Kleinberg,
*Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893v1, Corollary 4, p. 24).
Fix `n, m`, `q > 0`, `α > 0`. For every Schur-concave `f : ℝⁿ_{≥0} → ℝ_{≥0}` and every (possibly
randomized) policy `A`, the α-regret against an adaptive adversary satisfies
`Reg^max_{(n,m,q),α,f}(WF) ≤ Reg^max_{(n,m,q),α,f}(A)`; for every Schur-convex
`g : ℝⁿ_{≥0} → ℝ_{≥0}`, `Reg^min_{(n,m,q),α,g}(WF) ≤ Reg^min_{(n,m,q),α,g}(A)`.

Formalization Note (reading): the paper's cost `E[α f(OPT(A, E)) - f(A(E))]` presupposes that
the expectation exists. The statement assumes, for `f` (resp. `g`), that it is Borel measurable
**or** that the adaptive cost integrand of `A` is integrable against every adaptive sequence in
`E_{n,m,q}` (the paper's regret of `A` is then defined on every sequence). This covers every
deterministic `A` (one-point space) whatever `f`, and every measurable objective whatever `A`;
it excludes only a non-measurable objective together with a randomized policy for which some
adaptive sequence has no expected cost. The adaptive regret is the supremum (in `EReal`) over
adaptive sequences in `E_{n,m,q}` whose cost is integrable. The "or" between the `f` and `g`
claims is the conjunction. -/
theorem corollary_4 {n m : ℕ} {q α : ℝ} (hq : 0 < q) (hα : 0 < α) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → PolicyFn n)
    (hA : IsRandPolicy μ A) :
    (∀ f : (Fin n → ℝ) → ℝ, SchurConcaveOn f → NonnegObjective f →
      (Measurable f ∨ ∀ adv : AdaptiveSeq n, InAdaptClass m q adv →
        Integrable (adaptIntegrandMax m α f A adv) μ) →
      detAdaptRegMax n m q α f wfPolicy ≤ adaptRegMax n m q α f μ A) ∧
    (∀ g : (Fin n → ℝ) → ℝ, SchurConvexOn g → NonnegObjective g →
      (Measurable g ∨ ∀ adv : AdaptiveSeq n, InAdaptClass m q adv →
        Integrable (adaptIntegrandMin m α g A adv) μ) →
      detAdaptRegMin n m q α g wfPolicy ≤ adaptRegMin n m q α g μ A) := by sorry

end WaterFillingMinimax

-- Prove2me | Theorems.hex_19.hex_27.Thm_ScreeningFrontiers_lemma_4
-- name    : ScreeningFrontiers.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:51.498868+00:00
-- url     : https://prove2.me/theorems/192733da-f60b-512c-b96c-9f0bc4df9943
-- title:
--   Lemma 4 (Purification) — ⪯st-ordered lotteries are weakly improved by a deterministic mechanism
-- statement:
--   Let $Y\subseteq X$ be compact with a total order $\preceq$ along which $v$ has strict increasing differences, and $\mathcal A\subseteq\Delta(Y)$ totally ordered by $\preceq_{st}$. For every admissible type distribution, every IC and IR stochastic mechanism $(a,p)$ with $a(t)\in\mathcal A$, and every generalized quasilinear principal ($V$, $W$ continuous), there is a deterministic IC and IR mechanism $(x^\dagger,p^\dagger):T\to Y\times\mathbb R$ with $E[V(x^\dagger,t)+W(t)p^\dagger]\ge E[E_{x\sim a(t)}V(x,t)+W(t)p(t)]$.
--
--   Differences from the source:
--   - encoding: allocation space X augmented with the outside option ∅ (p. 10, footnote 11) → a compact metrizable space X with an isolated point o, v(o,·) = 0; the menu is stated as Xs ∪ {o}; reason: same objects: every menu contains ∅
--   - encoding: X a compact metric space → a compact metrizable topological space with its Borel σ-algebra; reason: no statement depends on the choice of metric
--   - encoding: mechanisms are measurable maps → measurable maps whose value and payment are integrable under the type distribution; reason: automatic for IC/IR mechanisms: the indirect utility is monotone and bounded, so payments are bounded
--   - encoding: F continuously differentiable with a positive density f on [t̲,t̄] → a density f continuous and positive on [t̲,t̄] with ∫ f = 1, t̲ < t̄; reason: same distributions
--   - encoding: ⪯st on ∆(Y) via monotone functions on (Y,⪯) → bounded measurable test functions monotone on Y; reason: the expectations must exist; equivalent for lotteries on Y
--   - encoding: generalized quasilinear preferences V(x,t) + W(t)·p with V, W continuous → V continuous on X × [t̲,t̄], W continuous on [t̲,t̄]; reason: same objects
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Lemma 4, p. 27

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Lemma 4 (Purification)** (arXiv:2602.20087v2, Lemma 4, p. 27). Let `(Y, ⪯)` be any compact
set of ordered allocations for which the agent's preferences satisfy strict increasing
differences. Consider any IC and IR mechanism `(a,p) : T → A × ℝ` where `A ⊆ ∆(Y)` is totally
ordered by `⪯st`. Then, for any generalized quasilinear preferences of the principal (ex post
objective `V(x,t) + W(t)·p` with `V`, `W` continuous), there exists a deterministic IC and IR
mechanism `(x†,p†) : T → Y × ℝ` that yields a weakly higher objective value than `(a,p)`.

Stated in the main model, under every admissible type distribution. -/
theorem lemma_4 {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt)
    (f : ℝ → ℝ) (hf : IsAdmissibleDensity tl th f)
    (Y : Set X) (hY : IsCompact Y) (r : X → X → Prop) (hr : IsTotalOn r Y)
    (hsid : ∀ y ∈ Y, ∀ y' ∈ Y, r y y' → y ≠ y' → ∀ t ∈ Icc tl th, ∀ t' ∈ Icc tl th, t < t' →
      v y' t - v y t < v y' t' - v y t')
    (Alot : Set (Measure X)) (hAlot : ∀ a ∈ Alot, IsLotteryOn Y a)
    (hAtot : ∀ a ∈ Alot, ∀ b ∈ Alot, stLE r Y a b ∨ stLE r Y b a)
    (V : X → ℝ → ℝ) (hV : ContinuousOn (fun z : X × ℝ => V z.1 z.2) (univ ×ˢ Icc tl th))
    (W : ℝ → ℝ) (hW : ContinuousOn W (Icc tl th))
    (mech : Mech (Measure X))
    (hmech : StochFeasible v (Icc tl th) univ (densityMeasure tl th f) mech)
    (hran : RangeIn (Icc tl th) Alot mech) :
    ∃ mech' : Mech X, Feasible v (Icc tl th) Y (densityMeasure tl th f) mech' ∧
      genObjective (lotteryValue V) W (densityMeasure tl th f) mech ≤
        genObjective V W (densityMeasure tl th f) mech' := by sorry

end ScreeningFrontiers

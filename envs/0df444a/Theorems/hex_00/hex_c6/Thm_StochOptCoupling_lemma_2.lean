-- Prove2me | Theorems.hex_00.hex_c6.Thm_StochOptCoupling_lemma_2
-- name    : StochOptCoupling.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:37.942262+00:00
-- url     : https://prove2.me/theorems/00c6ab20-eb15-5e98-aafe-f3dc91f4977d
-- title:
--   Lemma 2 (corrected: f bounded) — under min-closure the C-envelope of a bounded usc f lies in C
-- statement:
--   Let $X$ be compact Polish, let $C$ satisfy the standing assumptions of Section 2, and let $C$ be min-closed. For every bounded upper semicontinuous $f:X\to\mathbb R$, the $C$-envelope $\bar f(x)=\inf\{g(x):g\in C,\ g\ge f\}$ belongs to $C$.
--
--   Differences from the source:
--   - correction: "Fix any upper semicontinuous function f : X → ℝ" → f bounded upper semicontinuous (IsBddUSC f); reason: as printed the lemma is false: on X = [0,1] with C = all bounded usc functions (min-closed, satisfies (i)-(iv)), f(x) = −1/x for x > 0 and f(0) = 0 is usc and f̄ = f is unbounded, so f̄ ∉ C; the envelope is defined only for bounded usc f (p. 11) and the proof uses that f is bounded above (p. 50)
--   - encoding: C a convex cone of bounded usc functions with (i)-(iv) of Section 2 (p. 11, footnotes 6-7) → IsTestCone C; (iv) asks the pointwise limit of the decreasing sequence to be a bounded function; reason: for a decreasing sequence from a bounded member, a bounded limit is the same as a uniform bound
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Lemma 2, p. 50 (PDF 50)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone
import Definitions.hex_68.hex_62.Def_StochOptCoupling_StochOpt

open MeasureTheory ProbabilityTheory Filter Topology

namespace StochOptCoupling

/-- **Lemma 2** (arXiv:2603.11448v1, Lemma 2, p. 50; corrected: `f` bounded). If `C` is min-closed,
then the `C`-envelope `f̄(x) = inf {g(x) : g ∈ C, g ≥ f}` of a bounded upper semicontinuous `f` belongs
to `C`. (As printed, for every upper semicontinuous `f`, the lemma fails for `f` unbounded below.) -/
theorem lemma_2 {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (C : Set (X → ℝ)) (hC : IsTestCone C)
    (hmin : MinClosed C) (f : X → ℝ) (hf : IsBddUSC f) :
    envelope C f ∈ C := by sorry

end StochOptCoupling

-- Prove2me | Theorems.hex_3e.hex_93.Thm_NatInvMeasMWU_acip_of_unif_abs_cont
-- name    : NatInvMeasMWU.acip_of_unif_abs_cont
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:36:57.566834+00:00
-- url     : https://prove2.me/theorems/3e9385bc-29ab-5143-8eb6-2eff0b599737
-- title:
--   Uniformly absolutely continuous preimages give an acip (Krylov–Bogolyubov–Misiurewicz)
-- statement:
--   Let $Y$ be a compact metric space with its Borel $\sigma$-algebra, let $m$ be a finite Borel measure on $Y$, and let $f : Y \to Y$ be continuous. Suppose there is a set $X \subseteq Y$ with $m(X) > 0$ whose iterated preimages are **uniformly absolutely continuous** with respect to $m$: for every $\varepsilon > 0$ there is $\eta > 0$ such that for every measurable $S \subseteq Y$,
--
--   $$
--   m(S) < \eta \quad\Longrightarrow\quad m\bigl(X \cap f^{-n}(S)\bigr) \le \varepsilon \quad \text{for all } n \ge 0 .
--   $$
--
--   Then $f$ admits an invariant probability measure $\mu$ (that is, $f_*\mu = \mu$) that is absolutely continuous with respect to $m$.
--
--   This is the soft half of Misiurewicz's existence theorem for absolutely continuous invariant measures: once the uniform estimate of Proposition (3.8) is known, any weak-* limit of a subsequence of the Cesàro averages $\frac1n\sum_{i<n} f^i_*(m|_X)$ is an absolutely continuous invariant probability measure. It reduces the existence of an acip to a purely quantitative estimate on preimages.
--
--   **Formalization Note** $\varepsilon, \eta$ range over $[0,\infty]$ (`ℝ≥0∞`); the conclusion is `IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ ∧ μ ≪ m`.
-- source:
--   M. Misiurewicz, Absolutely continuous measures for certain maps of an interval, Publ. Math. IHÉS 53 (1981), 17–51, https://www.numdam.org/item/PMIHES_1981__53__17_0/ , p. 31 (§4, first paragraph: weak-* limit of Cesàro averages of f^i_*(λ)) together with Proposition (3.8), p. 30

import Mathlib

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace NatInvMeasMWU

theorem acip_of_unif_abs_cont {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (m : Measure Y) [IsFiniteMeasure m] (f : Y → Y) (hf : Continuous f)
    (X : Set Y) (hX0 : m X ≠ 0)
    (hU : ∀ ε : ℝ≥0∞, 0 < ε → ∃ η : ℝ≥0∞, 0 < η ∧ ∀ S : Set Y, MeasurableSet S → m S < η →
      ∀ n : ℕ, m (X ∩ f^[n] ⁻¹' S) ≤ ε) :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ ∧ μ ≪ m := by sorry

end NatInvMeasMWU

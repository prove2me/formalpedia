-- Prove2me | Theorems.hex_33.hex_2c.Thm_Kyprianou_Ch08_StageB_noZeroBeforeStrictRuinOfShiftedInfimumNull
-- name    : Kyprianou.Ch08.StageB.noZeroBeforeStrictRuinOfShiftedInfimumNull
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:47:15.16801+00:00
-- url     : https://prove2.me/theorems/332c9459-4ecb-55ea-801f-bf0356c6ea2a
-- title:
--   Shifted randomized infimum nullity excludes zeros before strict ruin
-- statement:
--   Suppose the reserve starts strictly positive on a sufficiently short right interval. At a countable family of positive times tending to zero, suppose that, on a positive current reserve, the later running infimum over a randomized horizon has zero joint probability of equaling the negative of that reserve. If the horizon measure gives positive mass to every positive open interval, then almost surely the reserve has no positive-time zero strictly before strict ruin.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The negative running infimum over an independently randomized
    horizon excludes exact zero visits before strict ruin. The required
    product-null events are the shifted infimum coinciding with the
    negative of a strictly positive current reserve. -/

theorem Kyprianou.Ch08.StageB.noZeroBeforeStrictRuinOfShiftedInfimumNull {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (μ : Measure ℝ) [SFinite μ]
    (hμ : ∀ a b : ℝ, 0 < a → a < b → 0 < μ (Ioo a b))
    (X : ℝ≥0 → Ω → ℝ) (δ : ℕ → ℝ≥0)
    (hδpos : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (hInitial : ∀ᵐ w ∂P, ∃ e : ℝ≥0, 0 < e ∧
      ∀ t : ℝ≥0, 0 < t → t < e → 0 < X t w) :
    let τ : Ω → WithTop ℝ≥0 := fun w =>
      sInf {t | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = t ∧ X u w < 0}
    let B : ℕ → Set (Ω × ℝ) := fun n =>
      {p | 0 < X (δ n) p.1 ∧
        sInf {y : ℝ | ∃ u : ℝ≥0, u ≤ p.2.toNNReal ∧
          y = X (δ n + u) p.1 - X (δ n) p.1} = -X (δ n) p.1}
    (∀ n, MeasurableSet (B n)) →
    (∀ n, (P.prod μ) (B n) = 0) →
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 < t → X t w = 0 → τ w ≤ (t : WithTop ℝ≥0) := by sorry

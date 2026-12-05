-- Prove2me | Theorems.hex_1c.hex_08.Thm_Kyprianou_Ch08_StageB_markedProductIntegralOfClockAgreement
-- name    : Kyprianou.Ch08.StageB.markedProductIntegralOfClockAgreement
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:17:05.233824+00:00
-- url     : https://prove2.me/theorems/1c080876-087e-5391-bb4f-bbca2ef95031
-- title:
--   Marked nonnegative product integral under agreement of clocks
-- statement:
--   Suppose a physical clock and its smaller measurable-space version agree on every set measurable in the smaller space. For any nonnegative marked reward measurable in the smaller product space, integration against the smaller clock times the mark measure equals integration against the physical clock times the mark measure.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Trim

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option linter.style.haveILetI false

/-- Passing from a restricted sigma-algebra to the ambient physical
    sigma-algebra preserves nonnegative marked integrals whenever the
    two clock measures agree on the smaller measurable sets. -/

theorem Kyprianou.Ch08.StageB.markedProductIntegralOfClockAgreement {A B : Type} (m₀ m₁ : MeasurableSpace A)
    [mB : MeasurableSpace B] (h : m₀ ≤ m₁)
    (μ₀ : @Measure A m₀) (μ₁ : @Measure A m₁)
    (ν : Measure B) [SFinite ν]
    (hμ : ∀ S : Set A, MeasurableSet[m₀] S → μ₀ S = μ₁ S)
    (g : A × B → ℝ≥0∞) (hg : Measurable[m₀.prod mB] g) :
    @lintegral (A × B) (m₀.prod mB) (@Measure.prod A B m₀ mB μ₀ ν) g =
      @lintegral (A × B) (m₁.prod mB) (@Measure.prod A B m₁ mB μ₁ ν) g := by sorry

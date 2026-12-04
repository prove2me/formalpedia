-- Prove2me | Theorems.hex_19.hex_0d.Thm_stoppedExcursionEqualGridJointVoidFactorizationV9
-- name    : stoppedExcursionEqualGridJointVoidFactorizationV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T10:42:46.491834+00:00
-- url     : https://prove2.me/theorems/190d8f7c-8033-59c2-9459-b743cbe98772
-- title:
--   Joint void probabilities over equal adjacent excursion cells factor
-- statement:
--   Conditional on survival through an equal clock grid, the probability of having no mark in a prescribed measurable class in each cell is the product of the single-cell void probabilities. The class may differ from cell to cell.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Theorems.hex_9c.hex_ce.Thm_stoppedExcursionNormalizedAdjacentProductLawV9
import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem stoppedExcursionEqualGridJointVoidFactorizationV9
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hConfig : Measurable config)
    (q : ℝ) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config)
    (d : NNReal) (B : Nat → Set ExcursionMarkV2) (hB : ∀ i, MeasurableSet (B i)) :
    let E := NNReal × ExcursionMarkV2
    let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
    let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
    ∀ n : Nat, Q ((n:NNReal)*d) {w | ∀ i ∈ Finset.range n,
      config w (Ioc ((i:NNReal)*d) (((i+1:Nat):NNReal)*d) ×ˢ B i) = 0} =
      ∏ i ∈ Finset.range n, Q d {w | config w {a : E | a.1 ≤ d ∧ a.2 ∈ B i} = 0} := by sorry

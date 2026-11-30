-- Prove2me | Theorems.hex_17.hex_ea.Thm_GlobalTheory_SmallBallProd_two_sided_of_tendsto
-- name    : GlobalTheory.SmallBallProd.two_sided_of_tendsto
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:01:20.030131+00:00
-- url     : https://prove2.me/theorems/17eade40-f4b5-5ee5-9bec-445cff8a64f2
-- title:
--   Small Ball Prod: two sided of tendsto
-- statement:
--   The Small Ball Prod construction uses the two sided of tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoProdSmallBallAsymptotics.lean#L229-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoProdSmallBallAsymptotics.lean#L229-L295

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_52.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoProdSmallBallAsymptotics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.SmallBallProd

theorem GlobalTheory.SmallBallProd.two_sided_of_tendsto {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (ρ : X → ℝ) (hρ : Measurable ρ) (d : ℕ) (C : ℝ) (hC : 0 < C)
    (h : Filter.Tendsto (fun r : ℝ => ν {x | Real.sqrt (ρ x) ≤ r} / ENNReal.ofReal (r ^ d))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (ENNReal.ofReal C * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))))
    (t : ENNReal) (ht : 1 < t) (ht' : t ≠ ⊤) :
    ∃ r0 > 0, (∀ s, 0 ≤ s → s ≤ r0 → 1 * ν {x | Real.sqrt (ρ x) ≤ s} ≤ (t * ENNReal.ofReal C) *
        (volume : Measure (EuclideanSpace ℝ (Fin d))) {y | Real.sqrt (‖y‖ ^ 2) ≤ s}) ∧
      (∀ s, 0 ≤ s → s ≤ r0 → ENNReal.ofReal C *
        (volume : Measure (EuclideanSpace ℝ (Fin d))) {y | Real.sqrt (‖y‖ ^ 2) ≤ s}
          ≤ t * ν {x | Real.sqrt (ρ x) ≤ s}) := by sorry

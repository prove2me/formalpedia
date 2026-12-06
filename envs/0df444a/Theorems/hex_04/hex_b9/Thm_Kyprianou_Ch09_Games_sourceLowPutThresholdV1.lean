-- Prove2me | Theorems.hex_04.hex_b9.Thm_Kyprianou_Ch09_Games_sourceLowPutThresholdV1
-- name    : Kyprianou.Ch09.Games.sourceLowPutThresholdV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T21:23:05.397809+00:00
-- url     : https://prove2.me/theorems/04b96a92-a85c-5cf4-b269-58de844ef326
-- title:
--   Unique interior exercise threshold at low penalty
-- statement:
--   Below the critical penalty the bounded-variation scale integral crosses the penalty at exactly one lower barrier.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.14; Baurdoux and Kyprianou (2008), §10.

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame

open Set MeasureTheory Kyprianou.Ch09.B1
open scoped NNReal
set_option autoImplicit false

/-- Below the critical premium the actual bounded-variation scale has a
unique lower barrier satisfying the premium equation. This analytic
statement does not choose a terminal payoff. -/

theorem Kyprianou.Ch09.Games.sourceLowPutThresholdV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X S : ℝ≥0 → Ω → ℝ) (ψ W : ℝ → ℝ) (d : ℝ) (Jm : Measure ℝ) (K δ : ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S Jm)
    (hMean : Integrable (S 1) P)
    (hM : 0 < (∫ w, S 1 w ∂P) ∧ (∫ w, S 1 w ∂P) < d)
    (hψ : 0 < ψ 1) (hK : 0 < K) (hδ : 0 < δ) (hW : IsScale ψ 0 W) :
    let p := d - ∫ w, S 1 w ∂P
    δ < gameCriticalPenalty K p (ψ 1) W →
      ∃! z, gameLowerBarrier K p (ψ 1) < z ∧ z < Real.log K ∧ gamePenaltyAt K (ψ 1) z W = δ := by sorry

-- Prove2me | Theorems.hex_1c.hex_f7.Thm_Kyprianou_Ch09_Games_putCriticalPenaltyPositiveV1
-- name    : Kyprianou.Ch09.Games.putCriticalPenaltyPositiveV1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-05T19:18:51.109593+00:00
-- url     : https://prove2.me/theorems/1cf7bcc8-3957-593f-be66-7a0fb23d37ff
-- title:
--   Strictly positive scale-function critical penalty
-- statement:
--   The positive scale primitive of a strictly positive logarithmic exponent gap gives a strictly positive critical penalty and hence a nonempty low-penalty range.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_0a.hex_e9.Def_Kyprianou_Ch09_CriticalPenalty

open MeasureTheory Set
open Kyprianou.Ch09.B1
set_option autoImplicit false

/-- With a strict exponent gap and a positive scale function, the original
low-penalty hypotheses are nonempty as a condition on the penalty. -/

theorem Kyprianou.Ch09.Games.putCriticalPenaltyPositiveV1 (K p r : ℝ) (W : ℝ → ℝ)
    (hK : 0 < K) (hp : 0 < p) (hpr : p < r)
    (hWc : ContinuousOn W (Ici (0:ℝ)))
    (hWp : ∀ u : ℝ, 0 < u → 0 < W u) :
    0 < gameCriticalPenalty K p r W ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < gameCriticalPenalty K p r W := by sorry

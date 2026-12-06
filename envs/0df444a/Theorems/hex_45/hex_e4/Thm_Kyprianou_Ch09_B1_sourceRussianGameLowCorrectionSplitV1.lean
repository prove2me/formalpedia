-- Prove2me | Theorems.hex_45.hex_e4.Thm_Kyprianou_Ch09_B1_sourceRussianGameLowCorrectionSplitV1
-- name    : Kyprianou.Ch09.B1.sourceRussianGameLowCorrectionSplitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T04:55:14.204705+00:00
-- url     : https://prove2.me/theorems/45e49f49-d607-54a9-9061-0cc062f8058d
-- title:
--   Low-penalty correction split
-- statement:
--   Use the integrable reward terms to separate the low-barrier correction from the main stopped payoff.
-- source:
--   Kyprianou (2006), Chapter 9.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
set_option autoImplicit false
open MeasureTheory Filter

/-- Removing the positive WH correction gives the two required optional
inequalities. Before exercise the occupation is unchanged and the
correction decreases. Before cancellation the occupation decreases and
the correction is unchanged. -/

theorem Kyprianou.Ch09.B1.sourceRussianGameLowCorrectionSplitV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (G B : Ω → ℝ) (v c b : ℝ) (hc : 0 ≤ c)
    (hG : Integrable G P) (hB : Integrable B P) :
    let U := fun w => G w + c * B w
    (((∫ w, U w ∂P) = v+c*b) → (∫ w, B w ∂P) ≤ b → v ≤ ∫ w, G w ∂P) ∧
    (((∫ w, U w ∂P) ≤ v+c*b) → (∫ w, B w ∂P) = b → (∫ w, G w ∂P) ≤ v) := by sorry

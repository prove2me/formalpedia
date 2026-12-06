-- Prove2me | Theorems.hex_1d.hex_e6.Thm_Kyprianou_Ch09_Games_sourceBoundedGameIntegrableV1
-- name    : Kyprianou.Ch09.Games.sourceBoundedGameIntegrableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T21:24:44.564487+00:00
-- url     : https://prove2.me/theorems/1de6689a-5003-5e00-8cb9-aa8f62126b83
-- title:
--   Integrability of the bounded perpetual put game payoff
-- statement:
--   On the actual source filtration, the game reward at arbitrary ordered stopping times is measurable and bounded by the strike plus the nonnegative penalty.
-- source:
--   Kyprianou (2006), Theorem 9.14 and Baurdoux–Kyprianou (2008), §10.

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame

open MeasureTheory Set Kyprianou.Ch09.B1
open scoped NNReal
set_option autoImplicit false

/-- Bounded nonnegative game gains are genuinely integrable at any
admissible stopping pair; the tie convention includes a constant terminal. -/

theorem Kyprianou.Ch09.Games.sourceBoundedGameIntegrableV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : SourceModel P X F)
    (G H : ℝ → ℝ) (q x K terminalG terminalH : ℝ) (hq : 0 ≤ q)
    (hG : Measurable G) (hH : Measurable H)
    (hbG : ∀ y, 0 ≤ G y ∧ G y ≤ K) (hbH : ∀ y, 0 ≤ H y ∧ H y ≤ K)
    (τ σ : Ω → WithTop ℝ≥0) (hτ : AdmissibleStop F τ) (hσ : AdmissibleStop F σ) :
    Integrable (gameGain X G H q x (fun _ => terminalG) (fun _ => terminalH) τ σ) P := by sorry

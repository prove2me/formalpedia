-- Prove2me | Theorems.hex_08.hex_80.Thm_Noba2021_Bridges_firstMarkCoreExitExpectation
-- name    : Noba2021.Bridges.firstMarkCoreExitExpectation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:24.46294+00:00
-- url     : https://prove2.me/theorems/0880a775-25af-5f06-8a32-e3483d6df42c
-- title:
--   Independent first mark turns the core exit head into a higher-discount exit
-- statement:
--   If the chosen side exits first and before the independent exponential mark, integrate the exponential survival factor.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_dc.hex_a6.Thm_Noba2021_Bridges_exponentialClockDiscountSurvival
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.firstMarkCoreExitExpectation {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q r : ℝ) (hq : 0<q) (hr : 0<r) (A B : Ω → WithTop ℝ≥0)
    (hA : Measurable A) (hB : Measurable B) :
    (∫ p : Ω × ℝ, if A p.1<B p.1 ∧ A p.1≠⊤ ∧ (↑((A p.1).untopD 0):ℝ)<p.2
      then disc q (A p.1) else 0 ∂(P.prod (expMeasure r))) =
      ∫ ω, if A ω<B ω then disc (q+r) (A ω) else 0 ∂P := by sorry

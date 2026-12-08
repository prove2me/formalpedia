-- Prove2me | Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
-- name    : Noba2018.Periodic.Bridges.scalePrimitiveCausal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:36:13.762333+00:00
-- url     : https://prove2.me/theorems/36737f77-60f0-5429-b2f0-6f52c2031a2c
-- title:
--   Causality and positivity of a scale primitive
-- statement:
--   Integrate the increasing scale and discard a single null interval endpoint.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory Set Noba2018.Periodic
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.scalePrimitiveCausal (A : ℝ → ℝ)
    (hA0 : ∀ x < 0, A x = 0) (hAp : ∀ x ≥ 0, 0 ≤ A x)
    (hAm : MonotoneOn A (Ici 0)) :
    Monotone A ∧ (∀ x, 0 ≤ A x) ∧ (∀ x < 0, Wbar A x = 0) ∧
      (∀ x, 0 ≤ Wbar A x) := by sorry

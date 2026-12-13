-- Prove2me | Theorems.hex_33.hex_99.Thm_RefractedLevy2010_Bridges_discountedClockBudget
-- name    : RefractedLevy2010.Bridges.discountedClockBudget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:52:20.757888+00:00
-- url     : https://prove2.me/theorems/339937eb-dbc1-59ab-9a60-2fb1e974392f
-- title:
--   Integrate discount up to a finite or infinite clock
-- statement:
--   Calculate the exponential primitive; for infinite lifetime use the entire positive half-line.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Classical
noncomputable section

theorem RefractedLevy2010.Bridges.discountedClockBudget (q : ℝ) (hq : 0 < q) (T : ℝ≥0∞) :
    (∫⁻ t in Ioi (0 : ℝ),
      if ENNReal.ofReal t < T then ENNReal.ofReal (Real.exp (-q*t)) else 0) =
    ENNReal.ofReal ((1-(if T < ⊤ then Real.exp (-q*T.toReal) else 0))/q)  := by sorry

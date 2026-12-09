-- Prove2me | Theorems.hex_19.hex_6b.Thm_Renaud2019_Parisian_Bridges_initialShiftStieltjes
-- name    : Renaud2019.Parisian.Bridges.initialShiftStieltjes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:50:17.884242+00:00
-- url     : https://prove2.me/theorems/196bc03f-f00e-5a69-9cce-bbe348b17114
-- title:
--   A positive-time cumulative shift adds an atom at zero
-- statement:
--   Identify Stieltjes masses on half-open intervals after separating the initial atom.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Increasing real paths starting at zero and differing by a constant at
strictly positive times have Stieltjes measures differing by an atom at zero. -/

theorem Renaud2019.Parisian.Bridges.initialShiftStieltjes (F G : ℝ → ℝ) (hF : Monotone F) (hG : Monotone G)
    (c : ℝ) (hc : 0 ≤ c) (h0 : ∀ t ≤ 0, F t = 0 ∧ G t = 0)
    (hShift : ∀ t > 0, F t = c+G t) :
    hF.stieltjesFunction.measure = hG.stieltjesFunction.measure +
      ENNReal.ofReal c • Measure.dirac (0 : ℝ) := by sorry

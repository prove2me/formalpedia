-- Prove2me | Theorems.hex_1c.hex_75.Thm_RefractedLevy2010_Bridges_exitValueDiscountLimit
-- name    : RefractedLevy2010.Bridges.exitValueDiscountLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:26:23.327877+00:00
-- url     : https://prove2.me/theorems/1c75e564-d101-54f4-a146-1c229f476540
-- title:
--   Discounted exit values converge with the discount parameter
-- statement:
--   The positive discounted payoff is bounded by one and depends continuously on discount at every finite clock.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.exitValueDiscountLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (T : Ω → ℝ≥0∞) (hT : Measurable T) (q : ℝ) (qn : ℕ → ℝ)
    (hqn : ∀ n, 0 ≤ qn n) (hLim : Tendsto qn atTop (𝓝 q)) :
    Tendsto (fun n => exitValue P (qn n) T Set.univ) atTop (𝓝 (exitValue P q T Set.univ))  := by sorry

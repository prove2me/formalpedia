-- Prove2me | Theorems.hex_3d.hex_86.Thm_RefractedLevy2010_Bridges_twoClockUpperPayoffLimit
-- name    : RefractedLevy2010.Bridges.twoClockUpperPayoffLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:41:36.170269+00:00
-- url     : https://prove2.me/theorems/3d86e6c7-ae35-5efe-995e-040fc1d726d1
-- title:
--   Upper-before-lower discounted exit payoff converges with both passage clocks
-- statement:
--   Upper-before-lower discounted exit payoff converges with both passage clocks.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped Topology ENNReal NNReal
noncomputable section

theorem RefractedLevy2010.Bridges.twoClockUpperPayoffLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℝ) (hq : 0<q)
    (T S : Ω → ℝ≥0∞) (Tn Sn : ℕ → Ω → ℝ≥0∞)
    (hTm : Measurable T) (hSm : Measurable S)
    (hTnm : ∀ n,Measurable (Tn n)) (hSnm : ∀ n,Measurable (Sn n))
    (hT : ∀ᵐ ω ∂P,Tendsto (fun n => Tn n ω) atTop (𝓝 (T ω)))
    (hS : ∀ᵐ ω ∂P,Tendsto (fun n => Sn n ω) atTop (𝓝 (S ω)))
    (hTie : ∀ᵐ ω ∂P,T ω=S ω → T ω=⊤) :
    Tendsto (fun n => exitValue P q (Tn n) {ω | Tn n ω<Sn n ω}) atTop
      (𝓝 (exitValue P q T {ω | T ω<S ω}))  := by sorry

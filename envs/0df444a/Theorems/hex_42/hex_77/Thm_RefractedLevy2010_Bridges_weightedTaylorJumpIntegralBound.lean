-- Prove2me | Theorems.hex_42.hex_77.Thm_RefractedLevy2010_Bridges_weightedTaylorJumpIntegralBound
-- name    : RefractedLevy2010.Bridges.weightedTaylorJumpIntegralBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:05:54.747084+00:00
-- url     : https://prove2.me/theorems/4277f5dd-f520-522d-add7-147dfcdd6037
-- title:
--   Tonelli bounds the weighted small-jump Taylor remainder by its second moment
-- statement:
--   Tonelli bounds the weighted small-jump Taylor remainder by its second moment.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped ENNReal NNReal
noncomputable section

theorem RefractedLevy2010.Bridges.weightedTaylorJumpIntegralBound (F : ℝ → ℝ) (hF : ContDiffOn ℝ 2 F (Ioi 0))
    (r b T ε : ℝ) (hr : 0≤r) (hb : ε<b) (hε : 0<ε)
    (ν : Measure ℝ) [SigmaFinite ν] (hFm : Measurable F) :
    let g (z : ℝ) := ENNReal.ofReal (Real.exp (-r*z)*|deriv (deriv F) z|)
    (∫⁻ x in Ioc b T,(∫⁻ y in Ioo (-ε) 0,ENNReal.ofReal
      (Real.exp (-r*x)*|F (x+y)-F x-deriv F x*y|) ∂ν)) ≤
      (∫⁻ y in Ioo (-ε) 0,ENNReal.ofReal (y^2) ∂ν)*(∫⁻ z in Ioc (b-ε) T,g z)  := by sorry

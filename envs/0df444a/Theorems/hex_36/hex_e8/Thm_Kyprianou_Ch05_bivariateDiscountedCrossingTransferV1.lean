-- Prove2me | Theorems.hex_36.hex_e8.Thm_Kyprianou_Ch05_bivariateDiscountedCrossingTransferV1
-- name    : Kyprianou.Ch05.bivariateDiscountedCrossingTransferV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:29:09.741696+00:00
-- url     : https://prove2.me/theorems/36e8e321-9eae-575f-98e1-8ece4b1fe820
-- title:
--   bivariateDiscountedCrossingTransferV1
-- statement:
--   Equality of path laws transfers expectations of measurable crossing functionals.
-- source:
--   Kyprianou (2006), Chapter 5, Exercises 5.2 and 5.4

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.bivariateDiscountedCrossingTransferV1
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (Q : Measure Λ) (X Y : NNReal → Ω → ℝ)
    (U V : NNReal → Λ → ℝ) (H : (NNReal → ℝ × ℝ) → ENNReal)
    (hH : Measurable H) (hXY : AEMeasurable (fun w t => (X t w,Y t w)) P)
    (hUV : AEMeasurable (fun w t => (U t w,V t w)) Q)
    (hLaw : P.map (fun w t => (X t w,Y t w)) = Q.map (fun w t => (U t w,V t w))) :
    (∫⁻ w, H (fun t => (X t w,Y t w)) ∂P) =
    (∫⁻ w, H (fun t => (U t w,V t w)) ∂Q) := by sorry

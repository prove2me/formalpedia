-- Prove2me | Theorems.hex_45.hex_43.Thm_Kyprianou_Ch10_LampertiRepair_true_reverse_clock_interior_hits_positive_finite_band
-- name    : Kyprianou.Ch10.LampertiRepair.true_reverse_clock_interior_hits_positive_finite_band
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:24:05.176539+00:00
-- url     : https://prove2.me/theorems/4543bafd-913c-5a0f-a082-607b00b563f2
-- title:
--   Positive operational times before the exit evaluate strictly inside the physical pre-exit interval
-- statement:
--   Occupation is zero initially. Evaluating at the clamped inverse gives the requested level, so a strictly interior level evaluates strictly between physical zero and the endpoint, where the actual path agrees with its clipped weight.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.IntermediateValue

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.true_reverse_clock_interior_hits_positive_finite_band
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω)
    (clip : ℝ → ℝ≥0) (b : Time) (hclip : Measurable clip)
    (hi : ∀ a z : ℝ, IntervalIntegrable (fun r => (clip r : ℝ)) volume a z)
    (δ : ℝ) (hδ : 0 < δ) (hpos : ∀ r, δ ≤ (clip r : ℝ))
    (hAgree : ∀ r ∈ Ioo (0 : ℝ) (b : ℝ), Y r.toNNReal w = clip r)
    (s : ℝ) (hs : 0 < s) (hSb : ENNReal.ofReal s < Clock.occupation Y w b) :
    let a := (min (Clock.inverse (Clock.occupation Y w) (ENNReal.ofReal s)) (b : Mass)).toNNReal
    0 < a ∧ a < b ∧ Y a w = (clip (a : ℝ) : Mass) := by sorry

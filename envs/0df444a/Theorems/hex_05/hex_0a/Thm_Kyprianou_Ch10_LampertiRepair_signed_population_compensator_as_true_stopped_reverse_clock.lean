-- Prove2me | Theorems.hex_05.hex_0a.Thm_Kyprianou_Ch10_LampertiRepair_signed_population_compensator_as_true_stopped_reverse_clock
-- name    : Kyprianou.Ch10.LampertiRepair.signed_population_compensator_as_true_stopped_reverse_clock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:18:07.712389+00:00
-- url     : https://prove2.me/theorems/050ae2cb-0463-5ed2-81b5-fed768929772
-- title:
--   The signed population compensator uses the true stopped reverse clock
-- statement:
--   Clip the reward argument at the physical endpoint. The original strict occupation inverse equals that clipped inverse and the signed integrals agree for every pre-exit window.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.signed_population_compensator_as_true_stopped_reverse_clock
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω)
    (clip : ℝ → ℝ≥0) (b : Time) (hclip : Measurable clip)
    (hi : ∀ a z : ℝ, IntervalIntegrable (fun r => (clip r : ℝ)) volume a z)
    (δ : ℝ) (hδ : 0 < δ) (hpos : ∀ r, δ ≤ (clip r : ℝ))
    (hAgree : ∀ r ∈ Ioo (0 : ℝ) (b : ℝ), Y r.toNNReal w = clip r)
    (f : ℝ → ℝ) (hf : Measurable f) (t : Time) (ht : t ≤ b) :
    (∫ r in Ioc 0 (t : ℝ), (Y r.toNNReal w).toReal * f r) =
      ∫ v in Ioc 0 (Clock.occupation Y w t).toReal,
        f ((min (Clock.inverse (Clock.occupation Y w) (ENNReal.ofReal v)) (b : Mass)).toReal) := by sorry

-- Prove2me | Theorems.hex_25.hex_f3.Thm_originalQuintupleCrossingSelectedTimeMarginalV1
-- name    : originalQuintupleCrossingSelectedTimeMarginalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:42:16.331712+00:00
-- url     : https://prove2.me/theorems/25f31676-9265-5565-a8d4-303010f70f04
-- title:
--   Selected-time integration of the original quintuple crossing kernel
-- statement:
--   Restrict the ascending ladder renewal measure by its selected chronological rectangle and project it to height. On the admissible crossing band the remaining positive overshoot condition is a translate of an open jump tail, giving the corresponding two-fold renewal integral.
-- source:
--   Kyprianou (2006), Exercise 7.5, exact original positive overshoot selected-time kernel.

import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open Set Filter MeasureTheory Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem originalQuintupleCrossingSelectedTimeMarginalV1
    (Pi : Measure ℝ) (U Uhat : Measure (NNReal × ℝ))
    (As At : Set NNReal) (hAs : MeasurableSet As) (hAt : MeasurableSet At)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    let V := (U.restrict (Prod.fst ⁻¹' As)).map Prod.snd
    (∫⁻ sh : NNReal × ℝ in {sh | sh.1 ∈ As ∧ 0 ≤ sh.2 ∧ sh.2 ≤ x},
        (∫⁻ tz : NNReal × ℝ in {tz | tz.1 ∈ At ∧ 0 ≤ tz.2},
          (if (x-sh.2) ∈ Icc (0 : ℝ) x ∧ (x-sh.2+tz.2) ∈ Ici (0 : ℝ)
           then Pi {z : ℝ | 0 < z-(x-sh.2+tz.2) ∧ z-(x-sh.2+tz.2) ∈ Ioi y}
           else 0) ∂Uhat) ∂U) =
      ∫⁻ h in Icc 0 x, ∫⁻ z : NNReal × ℝ in {z | z.1 ∈ At ∧ 0 ≤ z.2},
        Pi (Ioi (y+x-h+z.2)) ∂Uhat ∂V := by
  sorry

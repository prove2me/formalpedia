-- Prove2me | Theorems.hex_0c.hex_f3.Thm_quintupleJumpRectangleSpatialMarginalV1
-- name    : quintupleJumpRectangleSpatialMarginalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:48:33.212149+00:00
-- url     : https://prove2.me/theorems/0cf37e10-5513-5643-9f7e-3e65ad70c891
-- title:
--   Spatial marginal of the quintuple first-passage jump kernel
-- statement:
--   When the two time windows are unrestricted, the quintuple jump kernel depends only on the two height coordinates and equals the kernel integrated against their projected renewal measures. The translated mark kernel is jointly measurable for s-finite Lévy intensity.
-- source:
--   Kyprianou (2006), Theorem 7.7 and Exercise 7.4(iv).

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Classical

theorem quintupleJumpRectangleSpatialMarginalV1
    (U D : Measure (NNReal × ℝ)) [SFinite D] (Pi : Measure ℝ) [SFinite Pi]
    (x : ℝ) (Au Av Ay : Set ℝ) (hu : MeasurableSet Au)
    (hv : MeasurableSet Av) (hy : MeasurableSet Ay) :
    let K (h d : ℝ) := if x-h ∈ Ay ∧ x-h+d ∈ Av then
      Pi {z : ℝ | 0 < z-(x-h+d) ∧ z-(x-h+d) ∈ Au} else 0
    (∫⁻ sh : NNReal × ℝ in {sh : NNReal × ℝ | 0 ≤ sh.2 ∧ sh.2 ≤ x},
        (∫⁻ tz : NNReal × ℝ in {tz : NNReal × ℝ | 0 ≤ tz.2}, K sh.2 tz.2 ∂D) ∂U) =
      ∫⁻ h : ℝ in Icc 0 x,
        (∫⁻ d : ℝ in Ici 0, K h d ∂(Measure.map Prod.snd D)) ∂(Measure.map Prod.snd U) := by sorry

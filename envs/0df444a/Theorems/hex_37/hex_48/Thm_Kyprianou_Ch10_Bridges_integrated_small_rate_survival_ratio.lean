-- Prove2me | Theorems.hex_37.hex_48.Thm_Kyprianou_Ch10_Bridges_integrated_small_rate_survival_ratio
-- name    : Kyprianou.Ch10.Bridges.integrated_small_rate_survival_ratio
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:29:23.778377+00:00
-- url     : https://prove2.me/theorems/37489422-f7c2-5d81-9109-84f796880311
-- title:
--   Small-rate limit of the integrated survival ratio
-- statement:
--   Normalize numerator and denominator by the common rate. The pointwise ratio tends to observation divided by initial value and is eventually dominated by twice that integrable ratio.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Bridges.integrated_small_rate_survival_ratio {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → Time) (hZ : Measurable Z) (hI : Integrable (fun w => (Z w : ℝ)) P)
    (x : Time) (hx : 0 < x) :
    Tendsto (fun r : Time => ∫ w,
      (1 - Real.exp (-((r : ℝ) * (Z w : ℝ)))) /
      (1 - Real.exp (-((r : ℝ) * (x : ℝ)))) ∂P)
      (nhdsWithin (0 : Time) (Ioi 0))
      (nhds (∫ w, (Z w : ℝ)/(x : ℝ) ∂P)) := by sorry

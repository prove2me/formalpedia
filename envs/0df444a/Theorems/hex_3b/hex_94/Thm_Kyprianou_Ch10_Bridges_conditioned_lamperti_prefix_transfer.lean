-- Prove2me | Theorems.hex_3b.hex_94.Thm_Kyprianou_Ch10_Bridges_conditioned_lamperti_prefix_transfer
-- name    : Kyprianou.Ch10.Bridges.conditioned_lamperti_prefix_transfer
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:20:19.588666+00:00
-- url     : https://prove2.me/theorems/3b94f2c3-b07f-5036-9b5b-0cb26e6dd3da
-- title:
--   The original Lamperti prefix law transfers to critical conditioning
-- statement:
--   The size-biased forward and population prefixes have the same weight on their shared original law. The stopped density transfers this weight.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Function
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity IsPopulationConditioning populationDensity)
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.conditioned_lamperti_prefix_transfer {ΩX ΩY : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    (X : Levy.PositiveJumpPaths ΩX) (hX : Levy.HasLevyLaw X) (Y : CSBPRaw ΩY)
    (x t : Time) (ht : 0 < t) (Q : Measure ΩX) [IsProbabilityMeasure Q]
    (hD : ∀ (r : Time) (E : Set ΩX), 0 < r → MeasurableSet[levyNaturalPast X r] E →
      Q E = ∫⁻ w in E, levyDensity X x r w ∂X.law (x : ℝ))
    (C : Conditioning.CandidateLaw ΩY)
    (hCY : IsPopulationConditioning Y 0 x C) (hQY : Conditioning.HasConditionedProbability C)
    (hm : Measurable (fun w : ΩX => fun s : {s : Time // s ≤ t} =>
      lampertiForward X (fun _ => ⊤) w s.1))
    (hLaw : (X.law (x : ℝ)).map (fun w : ΩX => fun s : {s : Time // s ≤ t} =>
      lampertiForward X (fun _ => ⊤) w s.1) =
      (Y.law x).map (fun w : ΩY => fun s : {s : Time // s ≤ t} => Y.process s.1 w)) :
    Q.map (fun w : ΩX => fun s : {s : Time // s ≤ t} =>
      ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w) (s.1 : Mass)).toNNReal w)) =
    C.tilted.map (fun w : ΩY => fun s : {s : Time // s ≤ t} => Y.process s.1 w) := by
  sorry

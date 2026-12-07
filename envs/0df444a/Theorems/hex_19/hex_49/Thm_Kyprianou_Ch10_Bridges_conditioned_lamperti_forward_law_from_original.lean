-- Prove2me | Theorems.hex_19.hex_49.Thm_Kyprianou_Ch10_Bridges_conditioned_lamperti_forward_law_from_original
-- name    : Kyprianou.Ch10.Bridges.conditioned_lamperti_forward_law_from_original
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:50:19.292865+00:00
-- url     : https://prove2.me/theorems/1949bd55-820b-54fc-9522-3ca0618e2a13
-- title:
--   The full forward Lamperti law transfers under critical conditioning
-- statement:
--   Match conditioned laws at each positive finite horizon and identify the path measures by measurable cylinders.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Function
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity IsPopulationConditioning populationDensity)
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.conditioned_lamperti_forward_law_from_original {ΩX ΩY : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    (X : Levy.PositiveJumpPaths ΩX) (hX : Levy.HasLevyLaw X) (Y : CSBPRaw ΩY)
    (x : Time) (Q : Measure ΩX) [IsProbabilityMeasure Q]
    (hD : ∀ (r : Time) (E : Set ΩX), 0 < r → MeasurableSet[levyNaturalPast X r] E →
      Q E = ∫⁻ w in E, levyDensity X x r w ∂X.law (x : ℝ))
    (C : Conditioning.CandidateLaw ΩY)
    (hCY : IsPopulationConditioning Y 0 x C) (hQY : Conditioning.HasConditionedProbability C)
    (hm : Measurable (fun w : ΩX => fun t : Time => lampertiForward X (fun _ => ⊤) w t))
    (hLaw : (X.law (x : ℝ)).map (fun w : ΩX => fun t : Time => lampertiForward X (fun _ => ⊤) w t) =
      (Y.law x).map (fun w : ΩY => fun t : Time => Y.process t w)) :
    Q.map (fun w : ΩX => fun t : Time =>
      ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w) (t : Mass)).toNNReal w)) =
    C.tilted.map (fun w : ΩY => fun t : Time => Y.process t w) := by
  sorry

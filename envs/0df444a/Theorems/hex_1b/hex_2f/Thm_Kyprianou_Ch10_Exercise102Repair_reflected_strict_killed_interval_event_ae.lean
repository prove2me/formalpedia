-- Prove2me | Theorems.hex_1b.hex_2f.Thm_Kyprianou_Ch10_Exercise102Repair_reflected_strict_killed_interval_event_ae
-- name    : Kyprianou.Ch10.Exercise102Repair.reflected_strict_killed_interval_event_ae
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T20:29:40.353323+00:00
-- url     : https://prove2.me/theorems/1b2f791b-5d69-508b-897a-36e7731c0ee5
-- title:
--   Reflecting a strict killed-interval event preserves its probability
-- statement:
--   The path a minus X swaps upper and lower exits and maps the spatial test by reflection.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
set_option autoImplicit false

theorem Kyprianou.Ch10.Exercise102Repair.reflected_strict_killed_interval_event_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Levy.PositiveJumpPaths Ω) (Z : Time → Ω → ℝ) (x a : ℝ)
    (hx : 0 ≤ x) (hZ : ∀ t w, Z t w = X.path 0 w - X.path t w)
    (hstart : ∀ᵐ w ∂P, X.path 0 w = x) (B : Set ℝ) (t : Time) :
    {w | (t : WithTop Time) <
        min (tauMinus (shifted Z (a-x)) 0 w) (tauPlus (shifted Z (a-x)) a w) ∧
        shifted Z (a-x) t w ∈ (fun y : ℝ => a-y) ⁻¹' B} =ᵐ[P]
      {w | (t : Mass) < min (Levy.firstStrictNegative X.path w) (firstAbove X a w) ∧
        X.path t w ∈ B} := by sorry

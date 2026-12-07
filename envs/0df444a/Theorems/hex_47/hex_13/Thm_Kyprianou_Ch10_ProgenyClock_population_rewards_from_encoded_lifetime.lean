-- Prove2me | Theorems.hex_47.hex_13.Thm_Kyprianou_Ch10_ProgenyClock_population_rewards_from_encoded_lifetime
-- name    : Kyprianou.Ch10.ProgenyClock.population_rewards_from_encoded_lifetime
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:51:53.744498+00:00
-- url     : https://prove2.me/theorems/471371d8-9ab7-5ae2-8e18-811c40795eed
-- title:
--   Both original population rewards are measurable functions of the encoded stopped path
-- statement:
--   Compact live bounds give the true total progeny, and rational upper observations give the occupation clock at the strict upcrossing.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open Kyprianou.Ch10.StageD (upcross extinction extendedProgenyLaplace populationSup)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3 LowerProgenyExitV3 discountedProgenyV3)
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.ProgenyClock.population_rewards_from_encoded_lifetime {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (x a q : Time) (L : Mass)
    (hStart : Y.process 0 w = (x : Mass)) (hxa : x ≤ a)
    (hPath : Measurable (fun z : ℝ => Y.process z.toNNReal w))
    (hRight : ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t)
    (hAbs : ∀ s t : Time, s ≤ t → Y.process s w = 0 → Y.process t w = 0)
    (hFinite : ∀ n : ℕ, x ≤ (n : Time) → ∀ τ : Time,
      upcross Y (n : Time) w = (τ : Mass) → Y.process τ w < ⊤)
    (hA : ∀ τ : Time, upcross Y a w = (τ : Mass) → Y.process τ w < ⊤)
    (hRay : ∀ t : Time, (encodeKilled (lampertiReverse Y w t)).2 ≠ 0 ↔ L ≤ (t : Mass))
    (hBound : ∀ b : Time, ∃ M : ℕ, ∀ t : Time, t ≤ b →
      (encodeKilled (lampertiReverse Y w t)).1 ≤ (M : ℝ) ∨
      (encodeKilled (lampertiReverse Y w t)).2 ≠ 0)
    (hVisible : ∀ (t : Time) (b : Mass), (encodeKilled (lampertiReverse Y w t)).2 = 0 →
      (a : ℝ) < (encodeKilled (lampertiReverse Y w t)).1 → (t : Mass) < b →
      ∃ r : ℚ, (Real.toNNReal (r : ℝ) : Mass) < b ∧
        (encodeKilled (lampertiReverse Y w (Real.toNNReal (r : ℝ)))).2 = 0 ∧
        (a : ℝ) < (encodeKilled (lampertiReverse Y w (Real.toNNReal (r : ℝ)))).1) :
    let V (t : Time) := encodeKilled (lampertiReverse Y w t)
    let low := ⨅ r : ℚ, if (V (Real.toNNReal (r : ℝ))).2 ≠ 0 then
      (Real.toNNReal (r : ℝ) : Mass) else ⊤
    let upper := ⨅ r : ℚ, if (V (Real.toNNReal (r : ℝ))).2 = 0 ∧
      (a : ℝ) < (V (Real.toNNReal (r : ℝ))).1 then (Real.toNNReal (r : ℝ) : Mass) else ⊤
    (upcross Y a w < extinction Y w ↔ upper < low) ∧
    (w ∈ LowerProgenyExitV3 Y a ↔ low < upper) ∧
    (upcross Y a w < extinction Y w →
      discountedProgenyV3 Y q w (upcross Y a w) = extendedProgenyLaplace q upper) ∧
    (w ∈ LowerProgenyExitV3 Y a →
      discountedProgenyV3 Y q w (extinction Y w) = extendedProgenyLaplace q low) := by
  sorry

-- Prove2me | Theorems.hex_15.hex_d5.Thm_Kyprianou_Ch10_LampertiRepair_uniformly_bounded_clamped_martingale_converges
-- name    : Kyprianou.Ch10.LampertiRepair.uniformly_bounded_clamped_martingale_converges
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:22:52.690884+00:00
-- url     : https://prove2.me/theorems/15d5fe6b-e64c-55ba-ae11-b7e075ccf04a
-- title:
--   A uniformly bounded clamped right-continuous martingale converges
-- statement:
--   The genuine clamped version retains the tested history martingale law, right continuity, and the pathwise cap bound.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

universe u

theorem Kyprianou.Ch10.LampertiRepair.uniformly_bounded_clamped_martingale_converges {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (M : Time → Ω → ℝ) (hM : Martingale M F P)
    (hR : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => M s w) (Ici t) t)
    (θ : Ω → Mass) (hθ : IsStoppingTime F θ) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ᵐ w ∂P, ∀ t : Time, (t : Mass) ≤ θ w → ‖M t w‖ ≤ C) :
    ∀ᵐ w ∂P, ∃ l : ℝ, Tendsto (fun t : Time => M (min (t : Mass) (θ w)).toNNReal w)
      atTop (𝓝 l) := by
  sorry

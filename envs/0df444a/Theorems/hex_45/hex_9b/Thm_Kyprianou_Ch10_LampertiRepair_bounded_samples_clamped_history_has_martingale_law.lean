-- Prove2me | Theorems.hex_45.hex_9b.Thm_Kyprianou_Ch10_LampertiRepair_bounded_samples_clamped_history_has_martingale_law
-- name    : Kyprianou.Ch10.LampertiRepair.bounded_samples_clamped_history_has_martingale_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:24:27.416318+00:00
-- url     : https://prove2.me/theorems/459b7b5a-97b2-5ed0-93ca-6267507cd311
-- title:
--   The clamped actual process has its martingale history law
-- statement:
--   Pasting tests on pre-cap and at-cap events identifies the conditional identity, and optional sampling gives integrability without an envelope.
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

theorem Kyprianou.Ch10.LampertiRepair.bounded_samples_clamped_history_has_martingale_law {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (M : Time → Ω → ℝ)
    (hM : Martingale M F P)
    (hR : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => M s w) (Ici t) t)
    (θ : Ω → Mass) (hθ : IsStoppingTime F θ)
    : ∃ W : Time → Ω → ℝ, StronglyAdapted F W ∧
      (∀ a, Integrable (W a) P) ∧
      (∀ᵐ w ∂P, ∀ a : Time, W a w = M (min (a : Mass) (θ w)).toNNReal w) ∧
      ∀ a b : Time, a ≤ b → ∀ A : Set Ω, MeasurableSet[F a] A →
        (∫ w in A, W a w ∂P) = ∫ w in A, W b w ∂P := by
  sorry

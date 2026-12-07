-- Prove2me | Theorems.hex_23.hex_63.Thm_Kyprianou_Ch10_LampertiRepair_actual_unbounded_stopped_history_optional_sampling_from_limits
-- name    : Kyprianou.Ch10.LampertiRepair.actual_unbounded_stopped_history_optional_sampling_from_limits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:11:38.754388+00:00
-- url     : https://prove2.me/theorems/236357f9-7051-55b7-968d-0a1515a55e8b
-- title:
--   Uniformly bounded capped samples preserve conditional expectations at extended stopping times
-- statement:
--   Test bounded optional sampling on the genuine finite slices of the earlier stopped event. Dominated convergence removes the deterministic cutoff, and the prescribed common terminal value handles an infinite earlier stop.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem Kyprianou.Ch10.LampertiRepair.actual_unbounded_stopped_history_optional_sampling_from_limits
    {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (M : Time → Ω → ℝ) (hM : Martingale M F P)
    (hR : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => M s w) (Ici t) t)
    (B : Time → ℝ) (hDom : ∀ a : Time, ∀ᵐ w ∂P, ∀ t ≤ a, ‖M t w‖ ≤ B a)
    (α β : Ω → Mass) (hα : IsStoppingTime F α) (hβ : IsStoppingTime F β)
    (hOrd : ∀ w, α w ≤ β w)
    (X Y : Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hUniform : ∀ᵐ w ∂P, ∀ n : ℕ, ‖M (min (n : Mass) (α w)).toNNReal w‖ ≤ C ∧
      ‖M (min (n : Mass) (β w)).toNNReal w‖ ≤ C)
    (hX : ∀ᵐ w ∂P, Tendsto (fun n : ℕ => M (min (n : Mass) (α w)).toNNReal w) atTop (𝓝 (X w)))
    (hY : ∀ᵐ w ∂P, Tendsto (fun n : ℕ => M (min (n : Mass) (β w)).toNNReal w) atTop (𝓝 (Y w)))
    (hInf : ∀ᵐ w ∂P, α w = ⊤ → X w = Y w)
    (A : Set Ω) (hA : MeasurableSet[hα.measurableSpace] A) :
    (∫ w in A, X w ∂P) = ∫ w in A, Y w ∂P := by sorry

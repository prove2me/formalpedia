-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.uniformly_bounded_clamped_martingale_limit_preserves_mean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T13:26:27.719675+00:00
-- url     : https://prove2.me/submissions/78bc33c9-8d40-4a8b-ae55-deee2b7bb6de

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Martingale.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (M W : Time → Ω → ℝ) (θ : Ω → Mass)
    (hW : StronglyAdapted F W)
    (hPast : ∀ a b : Time, a ≤ b →
      (∫ w, W a w ∂P) = ∫ w, W b w ∂P)
    (hEq : ∀ᵐ w ∂P, ∀ t : Time, W t w = M (min (t : Mass) (θ w)).toNNReal w)
    (C : ℝ) (hBound : ∀ᵐ w ∂P, ∀ t : Time, (t : Mass) ≤ θ w → ‖M t w‖ ≤ C)
    (Q : Ω → ℝ)
    (hLim : ∀ᵐ w ∂P, Tendsto (fun t : Time => M (min (t : Mass) (θ w)).toNNReal w)
      atTop (𝓝 (Q w))) :
    (∫ w, Q w ∂P) = ∫ w, M 0 w ∂P := by
  have hb (t : Time) : ∀ᵐ w ∂P, ‖W t w‖ ≤ C := by
    filter_upwards [hEq,hBound] with w he hc
    rw [he t]
    apply hc
    rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
    exact min_le_right _ _
  have ht : ∀ᵐ w ∂P, Tendsto (fun t : Time => W t w) atTop (𝓝 (Q w)) := by
    filter_upwards [hLim,hEq] with w hl he
    simpa only [he] using hl
  have hi := tendsto_integral_filter_of_dominated_convergence (fun _ : Ω => C)
    (Eventually.of_forall fun t : Time => (hW.stronglyMeasurable (i := t)).aestronglyMeasurable)
    (Eventually.of_forall hb) (integrable_const _) ht
  have h0 : (∫ w, W 0 w ∂P) = ∫ w, M 0 w ∂P := by
    apply integral_congr_ae
    filter_upwards [hEq] with w hw
    simpa using hw 0
  have he (t : Time) : (∫ w, W t w ∂P) = ∫ w, M 0 w ∂P :=
    (hPast 0 t zero_le).symm.trans h0
  have hj : Tendsto (fun t : Time => ∫ w, W t w ∂P) atTop (𝓝 (∫ w, M 0 w ∂P)) := by
    simpa only [he] using tendsto_const_nhds
  exact tendsto_nhds_unique hi hj

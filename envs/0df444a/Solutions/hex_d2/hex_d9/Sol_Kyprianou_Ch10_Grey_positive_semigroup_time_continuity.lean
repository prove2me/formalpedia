-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.positive_semigroup_time_continuity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T20:47:29.170061+00:00
-- url     : https://prove2.me/submissions/6148eb2b-2e6a-46d3-a62e-52faf8dbebcd

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LeftRight

open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem solution
    (u : ℝ≥0 → ℝ≥0 → ℝ≥0)
    (h0 : ∀ θ, u 0 θ = θ)
    (hS : ∀ t s θ, u (t+s) θ = u t (u s θ))
    (hM : ∀ t, Monotone (u t))
    (hθ : ∀ t θ, 0 < θ → ContinuousAt (u t) θ)
    (ht0 : ∀ θ, 0 < θ → Tendsto (fun s => u s θ) (nhds 0) (nhds θ))
    (θ : ℝ≥0) (hp : 0 < θ) :
    Continuous (fun s => u s θ) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain rfl | ht := eq_or_ne t 0
  · simpa [ContinuousAt,h0] using ht0 θ hp
  refine continuousAt_iff_continuous_left_right.mpr ⟨?_,?_⟩
  · have hdif : Tendsto (fun s : ℝ≥0 => t-s) (nhdsWithin t (Iic t)) (nhds 0) := by
      have hc : ContinuousAt (fun s : ℝ≥0 => t-s) t := (continuous_const.sub continuous_id).continuousAt
      have hh := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iic t))
      simpa only [tsub_self] using hh
    change Tendsto (fun s => u s θ) (nhdsWithin t (Iic t)) (nhds (u t θ))
    apply tendsto_order.mpr
    constructor
    · intro z hz
      haveI : NeBot (nhdsWithin θ (Iio θ)) := nhdsLT_neBot_of_exists_lt ⟨0,hp⟩
      have hnear : ∀ᶠ a in nhdsWithin θ (Iio θ), z < u t a :=
        ((hθ t θ hp).tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hz)
      have hA : ∀ᶠ a in nhdsWithin θ (Iio θ), 0 < a ∧ a < θ :=
        (Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds hp : ∀ᶠ a in nhds θ, a ∈ Ioi 0)).and self_mem_nhdsWithin
      obtain ⟨a,ha,ha0,haθ⟩ := (hnear.and hA).exists
      have hstep : ∀ᶠ s in nhdsWithin t (Iic t), u (t-s) a < θ :=
        ((ht0 a ha0).comp hdif).eventually (Iio_mem_nhds haθ)
      filter_upwards [self_mem_nhdsWithin, hstep] with s hs hsa
      have hh := hM s hsa.le
      rw [← hS, add_tsub_cancel_of_le (show s ≤ t from hs)] at hh
      exact ha.trans_le hh
    · intro z hz
      have hnear : ∀ᶠ b in nhdsWithin θ (Ioi θ), u t b < z :=
        ((hθ t θ hp).tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hz)
      obtain ⟨b,hb,hθb⟩ := (hnear.and (self_mem_nhdsWithin : ∀ᶠ b in nhdsWithin θ (Ioi θ), b ∈ Ioi θ)).exists
      have hstep : ∀ᶠ s in nhdsWithin t (Iic t), θ < u (t-s) b :=
        ((ht0 b (hp.trans hθb)).comp hdif).eventually (Ioi_mem_nhds hθb)
      filter_upwards [self_mem_nhdsWithin, hstep] with s hs hsb
      have hh := hM s hsb.le
      rw [← hS, add_tsub_cancel_of_le (show s ≤ t from hs)] at hh
      exact hh.trans_lt hb
  · have hdif : Tendsto (fun s : ℝ≥0 => s-t) (nhdsWithin t (Ici t)) (nhds 0) := by
      have hc : ContinuousAt (fun s : ℝ≥0 => s-t) t := (continuous_id.sub continuous_const).continuousAt
      have hh := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ici t))
      simpa only [tsub_self] using hh
    have hh := (hθ t θ hp).tendsto.comp ((ht0 θ hp).comp hdif)
    refine hh.congr' ?_
    have hsA : ∀ᶠ s in nhdsWithin t (Ici t), s ∈ Ici t := self_mem_nhdsWithin
    filter_upwards [hsA] with s hs
    change u t (u (s-t) θ) = u s θ
    rw [← hS, add_tsub_cancel_of_le (show t ≤ s from hs)]

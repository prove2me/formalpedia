-- Prove2me | solution 1 for Noba2021.Bridges.interiorAeNonnegativeBoundary
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:37:35.268759+00:00
-- url     : https://prove2.me/submissions/98d89bea-6d94-4d8d-9219-733538044b44

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (g : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hc : ContinuousAt g a)
    (h : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) a), 0 ≤ g x) :
    0 ≤ g a := by
  by_contra! hneg
  have he : {x : ℝ | g x < 0} ∈ 𝓝 a := hc.eventually_lt continuousAt_const hneg
  obtain ⟨ε,hε,hE⟩ := Metric.mem_nhds_iff.mp he
  let δ := min (a/2) (ε/2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hsub : Ioo (a-δ) a ⊆ Ioo (0:ℝ) a := by
    intro x hx
    exact ⟨by linarith [hx.1,min_le_left (a/2) (ε/2)],hx.2⟩
  have H := ae_mono (Measure.restrict_mono hsub le_rfl) h
  have hn : ∀ᵐ x ∂volume.restrict (Ioo (a-δ) a), False := by
    filter_upwards [H,ae_restrict_mem measurableSet_Ioo] with x hx hU
    have hM : x ∈ Metric.ball a ε := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith [hU.1,min_le_right (a/2) (ε/2)],by linarith [hU.2]⟩
    exact (hE hM).not_ge hx
  have hh := ae_iff.mp hn
  have hz : volume (Ioo (a-δ) a) = 0 := by
    simpa [Measure.restrict_apply] using hh
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hz
  linarith

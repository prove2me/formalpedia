-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.esscher_right_root_coefficient_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:32:58.236302+00:00
-- url     : https://prove2.me/submissions/f98c33a8-0e4e-45ba-8803-94878ca47dc6

import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Filter Set Topology

/-- Transfer the right slope of an exponent to the zero-discount
    quotient formed with its largest right root. If the selected Esscher
    parameter is a different root, the limit is zero instead. -/
theorem solution (ψ φ : ℝ → ℝ)
    (hR : ∀ q : ℝ, 0 ≤ q → 0 ≤ φ q ∧ ψ (φ q) = q)
    (hD : ∀ q : ℝ, 0 ≤ q → ∀ β : ℝ, 0 ≤ β → (φ q < β ↔ q < ψ β))
    (p c : ℝ) (hp : 0 ≤ p) (hc : ψ c = p) :
    (c ≠ φ p → Tendsto (fun h : ℝ => h / (φ (h+p)-c)) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    (c = φ p → ∀ d : ℝ,
      Tendsto (fun h : ℝ => (ψ (c+h)-ψ c)/h) (𝓝[>] (0 : ℝ)) (𝓝 d) →
      Tendsto (fun h : ℝ => h / (φ (h+p)-c)) (𝓝[>] (0 : ℝ)) (𝓝 d)) := by
  have hPos : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have hId : Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hShift : Tendsto (fun h : ℝ => h+p) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    simpa using hId.add (tendsto_const_nhds (x := p))
  have hAbove (h : ℝ) (hh : 0 < h) : φ p < φ (h+p) := by
    have hq : 0 ≤ h+p := by linarith
    by_contra! hn
    rcases eq_or_lt_of_le hn with he | he
    · have h := (hR (h+p) hq).2
      rw [he, (hR p hp).2] at h
      linarith
    · have h := (hD (h+p) hq (φ p) (hR p hp).1).mp he
      rw [(hR p hp).2] at h
      linarith
  have hLim : Tendsto (fun h : ℝ => φ (h+p)) (𝓝[>] (0 : ℝ)) (𝓝 (φ p)) := by
    apply tendsto_order.2
    refine ⟨?_, ?_⟩
    · intro a ha
      filter_upwards [hPos] with h hh
      exact ha.trans (hAbove h hh)
    · intro b hb
      have hb0 : 0 ≤ b := (hR p hp).1.trans hb.le
      have hPb : p < ψ b := (hD p hp b hb0).mp hb
      filter_upwards [hShift.eventually (Iio_mem_nhds hPb), hPos] with h hh hpos
      exact (hD (h+p) (by linarith) b hb0).mpr hh
  constructor
  · intro hne
    have hd : Tendsto (fun h : ℝ => φ (h+p)-c) (𝓝[>] (0 : ℝ)) (𝓝 (φ p-c)) :=
      hLim.sub tendsto_const_nhds
    change Tendsto ((fun h : ℝ => h) / fun h => φ (h+p)-c) (𝓝[>] (0 : ℝ)) (𝓝 0)
    simpa only [zero_div] using hId.div hd (sub_ne_zero.mpr hne.symm)
  · intro he d hs
    have hd : Tendsto (fun h : ℝ => φ (h+p)-c) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · simpa [he] using hLim.sub (tendsto_const_nhds (x := c))
      · filter_upwards [hPos] with h hh
        exact sub_pos.mpr (he ▸ hAbove h hh)
    refine (hs.comp hd).congr' ?_
    filter_upwards [hPos] with h hh
    have hRoot := (hR (h+p) (by linarith)).2
    change (ψ (c + (φ (h+p)-c)) - ψ c) / (φ (h+p)-c) = h / (φ (h+p)-c)
    rw [show c + (φ (h+p)-c) = φ (h+p) by ring, hRoot, hc, add_sub_cancel_right]

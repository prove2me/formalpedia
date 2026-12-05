-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.phi_tendsto_zero_from_scale_domain
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:57:29.929821+00:00
-- url     : https://prove2.me/submissions/ccf74f3a-9d49-4e5a-902e-bd93956eba83

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed

set_option autoImplicit false
open Filter Set Topology

/-- The largest-root curve in a Laplace threshold is continuous
at zero from positive discounts. -/
theorem solution (ψ φ : ℝ → ℝ)
    (h0 : 0 ≤ φ 0) (hψ0 : ψ (φ 0) = 0)
    (hD : ∀ q : ℝ, 0 ≤ q → ∀ β : ℝ, 0 ≤ β → (φ q < β ↔ q < ψ β)) :
    Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 (φ 0)) := by
  have hN : Ici (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
    Filter.mem_of_superset self_mem_nhdsWithin Ioi_subset_Ici_self
  have hq : ∀ᶠ q : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ q := hN
  apply tendsto_order.2
  refine ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [hq] with q hq
    have hlow : φ 0 ≤ φ q := by
      apply le_of_not_gt
      intro hlt
      have h := (hD q hq (φ 0) h0).mp hlt
      rw [hψ0] at h
      exact h.not_ge hq
    exact ha.trans_le hlow
  · intro a ha
    have ha0 : 0 ≤ a := h0.trans ha.le
    have hpos : 0 < ψ a := (hD 0 le_rfl a ha0).mp ha
    have hsmall : ∀ᶠ q : ℝ in 𝓝[>] (0 : ℝ), q < ψ a :=
      nhdsWithin_le_nhds (Iio_mem_nhds hpos)
    filter_upwards [hq, hsmall] with q hq hsmall
    exact (hD q hq a ha0).mpr hsmall

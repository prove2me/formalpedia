-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.esscherRootCriticalSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T03:54:34.207754+00:00
-- url     : https://prove2.me/submissions/7611c7eb-375f-4b16-b95e-d9a92197161c

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Ring

open Filter Set
open scoped Topology
set_option autoImplicit false

/-- At a differentiable Laplace exponent point, the removable Esscher
coefficient agrees with the derivative once the largest-root branch
approaches from the right. -/
theorem solution (ψ Φ : ℝ → ℝ) (c d : ℝ)
    (hd : HasDerivAt ψ d c)
    (hC : Tendsto (fun h : ℝ => Φ (h+ψ c)) (𝓝[>] 0) (𝓝 c))
    (hR : ∀ h : ℝ, 0 < h → c < Φ (h+ψ c) ∧ ψ (Φ (h+ψ c)) = h+ψ c) :
    Tendsto (fun h : ℝ => h / (Φ (h+ψ c)-c)) (𝓝[>] 0) (𝓝 d) := by
  have hSlope := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono _ fun _ hx => ne_of_gt hx)
  have hGate : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hRight : Tendsto (fun h : ℝ => Φ (h+ψ c)) (𝓝[>] 0) (𝓝[>] c) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hC,?_⟩
    exact hGate.mono fun h hh => (hR h hh).1
  refine (hSlope.comp hRight).congr' (hGate.mono fun h hh => ?_)
  change slope ψ c (Φ (h+ψ c)) = _
  rw [slope_def_field, (hR h hh).2, add_sub_cancel_right]

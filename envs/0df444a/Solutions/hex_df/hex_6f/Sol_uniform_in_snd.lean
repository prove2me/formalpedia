-- Prove2me | solution 1 for uniform_in_snd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:24:36.444335+00:00
-- url     : https://prove2.me/submissions/55ae856e-e15c-42d4-97bd-867b2474ee6f

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution {E : Type*} [PseudoMetricSpace E] {f : ℝ → ℝ → E} {b T : ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 b ×ˢ Icc 0 T)) {r₀ : ℝ} (hr₀ : r₀ ∈ Icc 0 b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ s ∈ Icc 0 b, |s - r₀| < η → ∀ θ ∈ Icc 0 T, dist (f s θ) (f r₀ θ) < ε := by
  have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨η, hη, h⟩ := hu ε hε
  refine ⟨η, hη, fun s hs hsη θ hθ => ?_⟩
  have := h (s, θ) ⟨hs, hθ⟩ (r₀, θ) ⟨hr₀, hθ⟩ (by simpa [Prod.dist_eq, Real.dist_eq] using hsη)
  simpa using this

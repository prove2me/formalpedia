-- Prove2me | solution 1 for RoughSurfaceScattering.singleLayer_value_continuous
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T02:10:16.64957+00:00
-- url     : https://prove2.me/submissions/e6edc65c-5e6d-4116-9028-1cd7c0ba0e85
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_f2.hex_43.Thm_RoughSurfaceScattering_upper_layer_boundary_trace
import Theorems.hex_49.hex_d2.Thm_RoughSurfaceScattering_upper_layer_trace_from_below

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : a < finf f)
    (ψ : ℝ → ℂ) (hψ : IsBC0AlphaGam f α ψ) (s : ℝ) :
    ∃ c : ℂ,
      Tendsto (fun x => singleLayer f k a 1 ψ x) (𝓝[Dplus f] (gpt f s)) (𝓝 c) ∧
      Tendsto (fun x => singleLayer f k a 1 ψ x) (𝓝[Dminus f] (gpt f s)) (𝓝 c) := by
  have hsg : surfGrad f (0 : ℝ → ℂ) = 0 := by
    funext t; ext i; fin_cases i <;> simp [surfGrad]
  have h1 : IsBC1AlphaGam f α (0 : ℝ → ℂ) :=
    ⟨⟨continuous_const, ⟨0, by simp⟩⟩, differentiable_const _,
      by rw [hsg]; exact ⟨continuous_const, ⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩
  have hz : ∀ x, doubleLayer f k a 1 (0 : ℝ → ℂ) x = 0 := fun x => by simp [doubleLayer]
  have hp := (upper_layer_boundary_trace f hf k hk α hα0 hα1 a ha 0 ψ h1 hψ).1 s
  have hm := upper_layer_trace_from_below f hf k hk α hα0 hα1 a ha 0 ψ h1 hψ s
  simp only [hz, zero_add, Pi.zero_apply, zero_div, add_zero, sub_zero] at hp hm
  exact ⟨_, hp, hm⟩

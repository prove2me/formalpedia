-- Prove2me | solution 1 for RoughSurfaceScattering.doubleLayer_value_jump
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T02:10:15.598176+00:00
-- url     : https://prove2.me/submissions/66c06a04-cfef-4efa-b001-e57532225dc5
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
    (φ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (s : ℝ) :
    ∃ c d : ℂ,
      Tendsto (fun x => doubleLayer f k a 1 φ x) (𝓝[Dplus f] (gpt f s)) (𝓝 c) ∧
      Tendsto (fun x => doubleLayer f k a 1 φ x) (𝓝[Dminus f] (gpt f s)) (𝓝 d) ∧ c - d = φ s := by
  have h0 : IsBC0AlphaGam f α (0 : ℝ → ℂ) := ⟨continuous_const, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  have hz : ∀ x, singleLayer f k a 1 (0 : ℝ → ℂ) x = 0 := fun x => by simp [singleLayer]
  have hp := (upper_layer_boundary_trace f hf k hk α hα0 hα1 a ha φ 0 hφ h0).1 s
  have hm := upper_layer_trace_from_below f hf k hk α hα0 hα1 a ha φ 0 hφ h0 s
  simp only [hz, add_zero] at hp hm
  exact ⟨_, _, hp, hm, by ring⟩

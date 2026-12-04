-- Prove2me | solution 1 for RoughSurfaceScattering.upper_layer_boundary_trace
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T03:20:36.868456+00:00
-- url     : https://prove2.me/submissions/f9e7e9e9-57a2-44dd-bb1e-40b2eafb3f38
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_68.hex_26.Thm_RoughSurfaceScattering_upper_layer_potential_regularity

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    (∀ s : ℝ, Tendsto (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x)
        (𝓝[Dplus f] (gpt f s))
        (𝓝 (doubleLayer f kp hm 1 φ (gpt f s) + singleLayer f kp hm 1 ψ (gpt f s) + φ s / 2))) ∧
      Continuous (fun t => doubleLayer f kp hm 1 φ (gpt f t) + singleLayer f kp hm 1 ψ (gpt f t)) := by
  obtain ⟨h1, -, h3, -, -⟩ := (upper_layer_potential_regularity f hf kp hkp α hα0 hα1 hm hhm).1 φ ψ hφ hψ
  exact ⟨h1, h3⟩

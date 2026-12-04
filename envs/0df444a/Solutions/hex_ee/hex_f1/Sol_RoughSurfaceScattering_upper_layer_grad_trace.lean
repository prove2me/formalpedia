-- Prove2me | solution 1 for RoughSurfaceScattering.upper_layer_grad_trace
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T03:20:44.297562+00:00
-- url     : https://prove2.me/submissions/62424de7-c690-46b1-877b-e8c1c24b4f91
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
    ∃ g : ℝ → (R2 →L[ℝ] ℂ), Continuous g ∧ ∀ s : ℝ,
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f kp hm 1 φ y + singleLayer f kp hm 1 ψ y) x)
        (𝓝[Dplus f] (gpt f s)) (𝓝 (g s)) := by
  exact ((upper_layer_potential_regularity f hf kp hkp α hα0 hα1 hm hhm).1 φ ψ hφ hψ).2.2.2.1

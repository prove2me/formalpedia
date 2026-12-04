-- Prove2me | solution 1 for RoughSurfaceScattering.layer_ansatz_normal_limits
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T16:55:14.281623+00:00
-- url     : https://prove2.me/submissions/86ba587b-a2ab-4ac6-8653-f9776f4575cc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_1a.hex_1b.Thm_RoughSurfaceScattering_ansatz_upper_normal_limit_exists
import Theorems.hex_0a.hex_e2.Thm_RoughSurfaceScattering_ansatz_lower_normal_limit_exists
import Theorems.hex_0c.hex_c3.Thm_RoughSurfaceScattering_ansatz_normal_limits_identify

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (s : ℝ) :
    ∃ a b : ℂ,
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f kp hm 1 φ y + singleLayer f kp hm 1 ψ y) x
        (normal f s)) (𝓝[Dplus f] (gpt f s)) (𝓝 a) ∧
      Tendsto (fun x => fderiv ℝ (fun y => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ y +
        singleLayer f km hp (-1) ψ y)) x (normal f s)) (𝓝[Dminus f] (gpt f s)) (𝓝 b) ∧
      a - (μ : ℂ) * b = (Mop f kp km μ hm hp φ ψ).2 s := by
  obtain ⟨a, ha⟩ := ansatz_upper_normal_limit_exists f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp φ ψ hφ hψ s
  obtain ⟨b, hb⟩ := ansatz_lower_normal_limit_exists f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp φ ψ hφ hψ s
  exact ⟨a, b, ha, hb,
    ansatz_normal_limits_identify f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp φ ψ hφ hψ s a b ha hb⟩

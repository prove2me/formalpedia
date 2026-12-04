-- Prove2me | solution 1 for RoughSurfaceScattering.doubleLayer_jump_limits
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T01:11:25.530117+00:00
-- url     : https://prove2.me/submissions/3cc8d82e-709f-4f90-b447-c4800073fc38
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_d9.hex_bc.Thm_RoughSurfaceScattering_doubleLayer_value_jump
import Theorems.hex_aa.hex_88.Thm_RoughSurfaceScattering_doubleLayer_normal_limits_exist

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : a < finf f)
    (φ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (s : ℝ) :
    (∃ c d : ℂ,
      Tendsto (fun x => doubleLayer f k a 1 φ x) (𝓝[Dplus f] (gpt f s)) (𝓝 c) ∧
      Tendsto (fun x => doubleLayer f k a 1 φ x) (𝓝[Dminus f] (gpt f s)) (𝓝 d) ∧ c - d = φ s) ∧
    (∃ c : ℂ,
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x (normalUp f s))
        (𝓝[Dplus f] (gpt f s)) (𝓝 c) ∧
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x (normalUp f s))
        (𝓝[Dminus f] (gpt f s)) (𝓝 c)) := by
  have haf : ∀ t, 0 < (1 : ℝ) * (f t - a) := fun t => by
    have : finf f ≤ f t := by
      obtain ⟨-, -, ⟨C, hC⟩, -, -⟩ := hf
      exact ciInf_le ⟨-C, by rintro _ ⟨s, rfl⟩; have := hC s; rw [abs_le] at this; linarith⟩ t
    linarith
  obtain ⟨c, hp, hm⟩ :=
    doubleLayer_normal_limits_exist f hf k hk α hα0 hα1 a 1 (Or.inl rfl) haf φ hφ s
  have e : normalUp f s = -normal f s := rfl
  refine ⟨doubleLayer_value_jump f hf k hk α hα0 hα1 a ha φ hφ s, -c, ?_, ?_⟩
  · exact hp.neg.congr fun x => by rw [e, map_neg]
  · exact hm.neg.congr fun x => by rw [e, map_neg]
